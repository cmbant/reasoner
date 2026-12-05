module

public import FormalResearch.ModularBootstrap.Mixtures.SourceOneLevelClusters
public import FormalResearch.ModularBootstrap.Mixtures.SourceNearOptMass

/-!
# `sr:single-level` for a common source (`spectral_rigidity.tex`, Corollary `sr:single-level`)

Packaging of the source one-level results for `CommonSource`, with `b`-free statements:
* part (a), `sr_single_level_src_a`: the exact support of every attaining measure in `{t ≥ T_V, |u| ≤ R_K}` is
  the set `{t_1^* < ... < t_K^*}` of positions independent of the measure, with `t_1^* = T_V`, and the first atomic
  weight obeys `d_1/(2π V J)(T_V) → Ai'(a_1)^{-2}` uniformly over attaining measures (`sr:ed1-exact`);
* part (b), `sr_single_level_src_b`: the raw first-cluster mass of exponentially near-optimal crossing measures
  obeys `sr:ed1-exact` (from `src_one_level_near_opt_mass`).

The asymptotic `sr:ed1-asym` with `b = c_0^*` at `(H_w)` is not stated here: it is `FiveTerm/SingleLevelC0Star`
(`one_level_near_opt_mass_c0`). Its `b`-dependence for `CommonSource` is the Cardy asymptote in
`src_one_level_near_opt_mass`, proved with `b = T_V - T_*`; the mixture form `b = T_mix - T_*` is not stated here.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Rigidity
  FormalResearch.Special FormalResearch.SignUncertainty FixedWeight

/-- **`sr:single-level` (a), common source** (`sr:ed1-exact` and the exact one-level clusters). For `R` strictly
between `|a_K|` and `|a_{K+1}|`, there are positions `t_1^*(c) = T_V(c) < ... < t_K^*(c)` (independent of the
attaining measure) such that, for every attaining crossing measure `ν` (`ν([T_V, ∞)^c) = 0`) and all large `c`,
the support of `ν` in `{t ≥ T_V, |u(t)| ≤ R}` is exactly `{t_k^*}`, and `d_1/(2πV J)(T_V) → Ai'(a_1)^{-2}`
uniformly over such `ν`. -/
theorem sr_single_level_src_a (C : CommonSource) (K : ℕ) (hK : 1 ≤ K) {R : ℝ}
    (hlo : |airyZero K| < R) (hhi : R < |airyZero (K + 1)|) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) :
    ∃ tStar : Fin K → ℕ → ℝ,
      (∀ᶠ n in atTop, StrictMono (fun k => tStar k n) ∧ tStar ⟨0, hK⟩ n = C.src.T_V (c n) ∧
        ∀ k : Fin K, 0 < tStar k n ∧ |uAiry (c n) (tStar k n)| ≤ R) ∧
      (∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure C.src (c n / 12),
        m.ν (Ici (C.src.T_V (c n)))ᶜ = 0 →
        m.ν.support ∩ {t ∈ Ici (C.src.T_V (c n)) | |uAiry (c n) t| ≤ R} = Set.range (fun k => tStar k n)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure C.src (c n / 12),
        m.ν (Ici (C.src.T_V (c n)))ᶜ = 0 →
        |(m.ν {tStar ⟨0, hK⟩ n}).toReal /
            (2 * Real.pi * C.src.cardyV (c n / 12) (C.src.T_V (c n)) * jAiry (c n) (C.src.T_V (c n)))
          - airyNodeWeight 0| ≤ ε) := by
  obtain ⟨tStar, -, -, h3, -, h5, h6, -, -⟩ := src_one_level_clusters C K hK hlo hhi hc
  refine ⟨tStar, h3, h5.mono fun n h m hm => (h m hm).2, ?_⟩
  intro ε hε
  filter_upwards [h6 ε hε, h3] with n hn h3n m hm
  have h0 := hn m hm ⟨0, hK⟩
  rw [h3n.2.1] at h0 ⊢
  have e : (m.ν {C.src.T_V (c n)}).toReal /
      (2 * Real.pi * C.src.cardyV (c n / 12) (C.src.T_V (c n)) * jAiry (c n) (C.src.T_V (c n))) =
      spectralWeightSrc C.src (c n) (C.src.T_V (c n)) * (m.ν {C.src.T_V (c n)}).toReal := by
    unfold spectralWeightSrc
    ring
  rw [e]
  exact h0

/-- **`sr:single-level` (b), common source** (`sr:ed1-exact` for exponentially near-optimal spectra). For
`r ∈ (0, |a_1 - a_2|)` and `γ > 2πr/(3β)`, crossing measures `ν_n` with gaps `τ_n ≥ T_V(c_n) - η_n`,
`0 ≤ η_n ≤ exp(-γ c_n^{1/3})`, have raw first-cluster mass with the normalisation `2πV(c/12, T_V)J(T_V)` tending to
`Ai'(a_1)^{-2}`. This is `src_one_level_near_opt_mass`, first conjunct. -/
theorem sr_single_level_src_b (C : CommonSource) {r γ : ℝ}
    (hr : 0 < r) (hr_sep : r < |airyZero 1 - airyZero 2|)
    (hγ : 2 * Real.pi * r / (3 * betaTip) < γ)
    {c η : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hη : ∀ᶠ n in atTop, 0 ≤ η n ∧ η n ≤ Real.exp (-γ * (c n) ^ ((1 : ℝ) / 3)))
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ m : SourceCrossingMeasure C.src (c n / 12),
      ν n = m.ν ∧ m.ν (Ici (C.src.T_V (c n) - η n))ᶜ = 0) :
    Tendsto (fun n => (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal /
        (2 * Real.pi * C.src.cardyV (c n / 12) (C.src.T_V (c n)) * jAiry (c n) (C.src.T_V (c n))))
      atTop (𝓝 (airyNodeWeight 0)) :=
  (src_one_level_near_opt_mass C hr hr_sep hγ hc hη ν hν).1

/-- **`sr:ed1-asym` with `b = T_V - T_*`, common source** (second conjunct of `src_one_level_near_opt_mass`).
The offset is the explicit `b_c = T_V(c) - T_*(c)`; the identification `b_c = c_0^*(w,Q) + o(1)` of the paper is
not used. -/
theorem sr_single_level_src_b_asym (C : CommonSource) {r γ : ℝ}
    (hr : 0 < r) (hr_sep : r < |airyZero 1 - airyZero 2|)
    (hγ : 2 * Real.pi * r / (3 * betaTip) < γ)
    {c η : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hη : ∀ᶠ n in atTop, 0 ≤ η n ∧ η n ≤ Real.exp (-γ * (c n) ^ ((1 : ℝ) / 3)))
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ m : SourceCrossingMeasure C.src (c n / 12),
      ν n = m.ν ∧ m.ν (Ici (C.src.T_V (c n) - η n))ᶜ = 0) :
    let amp := 2 * Real.sqrt xiStar * (2 * xiStar) ^ (C.src.w - 1) * C.src.ampl xiStar /
        (Real.sqrt 3 * betaTip)
    Tendsto (fun n => (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal /
        (amp * airyNodeWeight 0 * (c n) ^ (-(1 / 6 : ℝ)) *
          Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n +
            (2 * Real.pi * |airyZero 1| / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
            (Real.pi / xiStar) * (C.src.T_V (c n) - TStar (c n)))))
      atTop (𝓝 1) :=
  (src_one_level_near_opt_mass C hr hr_sep hγ hc hη ν hν).2

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.sr_single_level_src_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sr_single_level_src_a

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.sr_single_level_src_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sr_single_level_src_b

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.sr_single_level_src_b_asym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sr_single_level_src_b_asym

end FormalResearch.ModularBootstrap.Mixtures
