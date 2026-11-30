module

public import FormalResearch.ModularBootstrap.Blowup.SlackFeasible
public import FormalResearch.ModularBootstrap.Blowup.ClarkNormLimit
public import FormalResearch.ModularBootstrap.Blowup.HbNormLimit
public import FormalResearch.ModularBootstrap.Blowup.NormLimitAbstract

/-!
# `bl:norm` for fixed-weight problems at `m₀ = 1, 2` (Langer variable)

Source: `CFT/modular_bootstrap/paper/blowup_limit.tex`, Lemma BL-N (`bl:norm`), `m₀ = 1` (Airy) and
`m₀ = 2` (Clark).  The transported densities `Ψ_n = psiTilde prob c'_n g_n` of tests `g_n` with
normalised vacuum slack `η_n → 0` (`IsSlackFeasible`) satisfy the standing assumptions
`DensitySeq` (`exists_densitySeq`, from `densityHyp_of_slack`), as soon as `c'_n → ∞` and the
thresholds are bounded in the Langer variable: `T_n ≤ Δ_{c'_n}(-K)` for one `K ≥ 0` (the paper's
"`s(T_j)` bounded above"). The abstract layer (`AiryNormLimit`, `ClarkNormLimit`) then gives

* (a) `limsup u_T(n) ≤ a₁` (resp. `z₂(α)`, resp. `t_m` for a general Hermite–Biehler datum), `u_T = chartUT c'_n T_n`;
* (b) if `u_T(n) → a₁` (only `liminf` is used): `Ψ_n → Ai²/((a₁-u)‖·‖₁)` (resp. `g_α/‖g_α‖₁`) locally
  uniformly on `ℂ` and in `L¹(ℝ)`, and the truncated total mass `∫ Re Ψ_n → 0`.

For Clark the prescribed node enters through the data: points `ũ_n → z₁(α)` with
`g_n(Δ_{c'_n}(ũ_n)) ≥ 0`.

Each theorem is the instance, for the `SlackDensityHyp` of a fixed-weight problem
(`slackDensityHyp_of_problem`), of the problem-independent version in `NormLimitAbstract`
(`airy_blnorm_of`, `clark_blnorm_of`, `hb_blnorm_of`).

The statements are in the transported (`u`-)variable of the Langer chart; the conversion to the
`s`-variable `Φ_j(s) = …` of the paper (with `(T - ξ̄ c')/c'^{1/3}` bookkeeping) is not formalised here.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Blowup

open FormalResearch.ModularBootstrap Crossing PoissonJensen WeightAxioms TipFront ConcreteBootstrap
  FixedWeightTip FormalResearch.Special FormalResearch.SignUncertainty

/-- The far-lobe mass is nonnegative. -/
lemma deltaLobe_nonneg' {prob : FixedWeightProblem} (D : UniformPropositionPData prob) {c' : ℝ}
    {g : ℝ → ℝ} (hc' : D.c₀ ≤ c') (hM : 0 < prob.cardyNorm (c' / 12) g) :
    0 ≤ deltaLobe prob D.r_1 c' g := by
  have hc'_pos : 0 < c' := D.hc₀_pos.trans_le hc'
  have hΔ_pos : 0 < virasoroDeltaChart c' (chartAC D.r_1 c' ^ 2) :=
    virasoroDeltaChart_pos hc'_pos
      (chart_real_abs_le_virasoro D.hr1_pos hc'_pos (by rw [abs_of_nonneg (sq_nonneg _)]))
  unfold deltaLobe
  exact mul_nonneg (inv_nonneg.mpr hM.le) (intervalIntegral.integral_nonneg hΔ_pos.le
    fun t ht => mul_nonneg (abs_nonneg _) (D.cardyV_nonneg hc' ht.1))

/-- **`SlackDensityHyp` for a fixed-weight problem**: the output of `densityHyp_of_slack` (Proposition P /
Lemma Q for tests with vacuum slack) with `psi = psiTilde prob`, `lobe = deltaLobe prob r₁`. -/
theorem slackDensityHyp_of_problem {prob : FixedWeightProblem} (D : UniformPropositionPData prob) :
    SlackDensityHyp D.r_1 D.p_e (fun c' T η g => IsSlackFeasible prob (c' / 12) T η g)
      (psiTilde prob) (deltaLobe prob D.r_1) := by
  refine ⟨D.hr1_pos, D.hp_e_nn, ?_⟩
  obtain ⟨c_S, C₀, C_gap, κ_gap, hcS, hC₀, hCg, hκ, key⟩ := densityHyp_of_slack D
  refine ⟨c_S, C₀, C_gap, κ_gap, D.hc₀_pos.trans_le hcS, hC₀, hCg, hκ, ?_⟩
  intro c' T η g hc' hη0 hη hsf hint
  obtain ⟨h1, h2, h3, h4⟩ := key hc' hη0 hη hsf hint
  exact ⟨deltaLobe_nonneg' D (hcS.trans hc') hsf.2.1, h1, h2, h3, h4⟩

/-- **The standing assumptions of `bl:norm` hold for slack-feasible tests with bounded threshold.**

For tests `g_n` with vacuum slack `η_n → 0` at `c'_n → ∞`, with `T_n ≤ Δ_{c'_n}(-K)` (bounded
`s(T_n)`), the transported densities, re-indexed along `max n N` (they agree with the original ones
for `n ≥ N`), form a `DensitySeq` with `R_n = A_{c'_n}²`, `ς_n = generalSigma`, `δ_n = δ_lobe + η_n`,
the thresholds are bounded below by `-K`, and the sign of `g_n(Δ u)` is that of `Re Ψ_n(u)` on the
disc.  (`exists_densitySeq_of` at `slackDensityHyp_of_problem`.) -/
theorem exists_densitySeq {prob : FixedWeightProblem} (D : UniformPropositionPData prob)
    {c' T η : ℕ → ℝ} {g : ℕ → ℝ → ℝ} {Q : ℕ → Prop} (hQ : ∀ᶠ n in atTop, Q n)
    (hc' : Tendsto c' atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hsf : ∀ᶠ n in atTop, IsSlackFeasible prob (c' n / 12) (T n) (η n) (g n))
    (hK : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, T n ≤ virasoroDeltaChart (c' n) (-K)) :
    ∃ (C₀ : ℝ) (N : ℕ),
      DensitySeq C₀ (fun n => chartAC D.r_1 (c' (max n N)) ^ 2)
        (fun n => generalSigma D.p_e (c' (max n N)))
        (fun n => deltaLobe prob D.r_1 (c' (max n N)) (g (max n N)) + η (max n N))
        (fun n => psiTilde prob (c' (max n N)) (g (max n N)))
        (fun n => chartUT (c' (max n N)) (T (max n N))) ∧
      (∃ x₀ : ℝ, ∀ n, x₀ ≤ chartUT (c' (max n N)) (T (max n N))) ∧
      (∀ n (u : ℝ), |u| ≤ chartAC D.r_1 (c' (max n N)) ^ 2 →
        (0 ≤ g (max n N) (virasoroDeltaChart (c' (max n N)) u) ↔
          0 ≤ (psiTilde prob (c' (max n N)) (g (max n N)) (u : ℂ)).re)) ∧
      ∀ n, Q (max n N) :=
  exists_densitySeq_of (slackDensityHyp_of_problem D) hQ hc' hη hη0 hsf hK

/-- **`bl:norm`, `m₀ = 1` (Airy), for fixed-weight problems.**  Tests `g_n` with vacuum slack
`η_n → 0` at `c'_n → ∞` and `T_n ≤ Δ_{c'_n}(-K)` (the paper's "`s(T_n)` bounded above").
(a) `limsup u_T(n) ≤ a₁`, where `u_T(n) = chartUT c'_n T_n`.
(b) if `liminf u_T(n) ≥ a₁`: `u_T(n) → a₁`, and the transported densities `psiTilde prob c'_n g_n`
converge to `Ai²/((a₁ - u)‖·‖₁)` locally uniformly on `ℂ` and in `L¹(ℝ)` (extended by `0` outside
`[-A_n², A_n²]`), and `∫_{-A_n²}^{A_n²} Re Ψ_n → 0`.  (`airy_blnorm_of` at
`slackDensityHyp_of_problem`.) -/
theorem airy_blnorm {prob : FixedWeightProblem} (D : UniformPropositionPData prob)
    {c' T η : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hc' : Tendsto c' atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hsf : ∀ᶠ n in atTop, IsSlackFeasible prob (c' n / 12) (T n) (η n) (g n))
    (hK : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, T n ≤ virasoroDeltaChart (c' n) (-K)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, chartUT (c' n) (T n) ≤ airyZero 1 + ε) ∧
    ((∀ x < airyZero 1, ∀ᶠ n in atTop, x ≤ chartUT (c' n) (T n)) →
      Tendsto (fun n => chartUT (c' n) (T n)) atTop (𝓝 (airyZero 1)) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun n => psiTilde prob (c' n) (g n)) airyProfile atTop
        (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
      Tendsto (fun n => ∫ x : ℝ, ‖(Icc (-(chartAC D.r_1 (c' n) ^ 2)) (chartAC D.r_1 (c' n) ^ 2)).indicator
        (fun x : ℝ => psiTilde prob (c' n) (g n) (x : ℂ)) x - airyProfile (x : ℂ)‖) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x in (-(chartAC D.r_1 (c' n) ^ 2))..(chartAC D.r_1 (c' n) ^ 2),
        (psiTilde prob (c' n) (g n) (x : ℂ)).re) atTop (𝓝 0)) :=
  airy_blnorm_of (slackDensityHyp_of_problem D) hc' hη hη0 hsf hK

/-- **`bl:norm`, `m₀ = 2` (Clark), for fixed-weight problems.**  As `airy_blnorm`, with the prescribed
node: points `ũ_n → z₁(α)` with `g_n(Δ_{c'_n}(ũ_n)) ≥ 0` (eventually), and `sin α ≠ 0`.  The limit
profile is `g_α/‖g_α‖₁` and the terminal node is `z₂(α)`. -/
theorem clark_blnorm {prob : FixedWeightProblem} (D : UniformPropositionPData prob) {α : ℝ}
    (hα : Real.sin α ≠ 0)
    {c' T η : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hc' : Tendsto c' atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hsf : ∀ᶠ n in atTop, IsSlackFeasible prob (c' n / 12) (T n) (η n) (g n))
    (hK : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, T n ≤ virasoroDeltaChart (c' n) (-K))
    (hnode : ∃ ũ : ℕ → ℝ, Tendsto ũ atTop (𝓝 (clarkNode α 1)) ∧
      ∀ᶠ n in atTop, 0 ≤ g n (virasoroDeltaChart (c' n) (ũ n))) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, chartUT (c' n) (T n) ≤ clarkNode α 2 + ε) ∧
    ((∀ x < clarkNode α 2, ∀ᶠ n in atTop, x ≤ chartUT (c' n) (T n)) →
      Tendsto (fun n => chartUT (c' n) (T n)) atTop (𝓝 (clarkNode α 2)) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun n => psiTilde prob (c' n) (g n)) (clarkProfile α) atTop
        (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
      Tendsto (fun n => ∫ x : ℝ, ‖(Icc (-(chartAC D.r_1 (c' n) ^ 2)) (chartAC D.r_1 (c' n) ^ 2)).indicator
        (fun x : ℝ => psiTilde prob (c' n) (g n) (x : ℂ)) x - clarkProfile α (x : ℂ)‖) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x in (-(chartAC D.r_1 (c' n) ^ 2))..(chartAC D.r_1 (c' n) ^ 2),
        (psiTilde prob (c' n) (g n) (x : ℂ)).re) atTop (𝓝 0)) :=
  clark_blnorm_of (slackDensityHyp_of_problem D) hα hc' hη hη0 hsf hK hnode

/-- info: 'FormalResearch.ModularBootstrap.Blowup.airy_blnorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_blnorm

/-- info: 'FormalResearch.ModularBootstrap.Blowup.clark_blnorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clark_blnorm

/-- **`bl:norm`, general `m₀`, for fixed-weight problems.**  As `clark_blnorm`, for a Hermite–Biehler
datum `D'` with prescribed nodes `S \ {t_m}`: for every node `t_i` points `ũ_{n,i} → t_i` with
`g_n(Δ_{c'_n}(ũ_{n,i})) ≥ 0` (eventually). -/
theorem hb_blnorm {prob : FixedWeightProblem} (D : UniformPropositionPData prob)
    (H : HermiteBiehlerData)
    {c' T η : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hc' : Tendsto c' atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hsf : ∀ᶠ n in atTop, IsSlackFeasible prob (c' n / 12) (T n) (η n) (g n))
    (hK : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, T n ≤ virasoroDeltaChart (c' n) (-K))
    (hnode : ∀ i : HbNodes H, ∃ ũ : ℕ → ℝ, Tendsto ũ atTop (𝓝 i.1) ∧
      ∀ᶠ n in atTop, 0 ≤ g n (virasoroDeltaChart (c' n) (ũ n))) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, chartUT (c' n) (T n) ≤ H.tm + ε) ∧
    ((∀ x < H.tm, ∀ᶠ n in atTop, x ≤ chartUT (c' n) (T n)) →
      Tendsto (fun n => chartUT (c' n) (T n)) atTop (𝓝 H.tm) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun n => psiTilde prob (c' n) (g n)) (normProfile H.G) atTop
        (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
      Tendsto (fun n => ∫ x : ℝ, ‖(Icc (-(chartAC D.r_1 (c' n) ^ 2)) (chartAC D.r_1 (c' n) ^ 2)).indicator
        (fun x : ℝ => psiTilde prob (c' n) (g n) (x : ℂ)) x - normProfile H.G (x : ℂ)‖) atTop
        (𝓝 0) ∧
      Tendsto (fun n => ∫ x in (-(chartAC D.r_1 (c' n) ^ 2))..(chartAC D.r_1 (c' n) ^ 2),
        (psiTilde prob (c' n) (g n) (x : ℂ)).re) atTop (𝓝 0)) :=
  hb_blnorm_of (slackDensityHyp_of_problem D) H hc' hη hη0 hsf hK hnode

/-- info: 'FormalResearch.ModularBootstrap.Blowup.hb_blnorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_blnorm

end FormalResearch.ModularBootstrap.Blowup
