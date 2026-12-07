module

public import FormalResearch.ModularBootstrap.Mixtures.O1Liminf
public import FormalResearch.ModularBootstrap.Mixtures.Duality
public import FormalResearch.ModularBootstrap.Mixtures.SourceRigidity
public import FormalResearch.ModularBootstrap.Mixtures.SourceNearOptVague
public import FormalResearch.ModularBootstrap.Mixtures.SourceNearOptMass
public import FormalResearch.ModularBootstrap.Mixtures.SingleLevelMixture
public import FormalResearch.ModularBootstrap.Mixtures.HBTheorem
public import FormalResearch.ModularBootstrap.Mixtures.HBTheoremSeq
public import FormalResearch.ModularBootstrap.Mixtures.MixtureHB
public import FormalResearch.ModularBootstrap.Mixtures.DominatedHB
public import FormalResearch.ModularBootstrap.Integrality.HBIntegerMixture
public import FormalResearch.ModularBootstrap.Integrality.HBReserveMixture
public import FormalResearch.ModularBootstrap.Integrality.IntegerObstructionSrc
public import FormalResearch.ModularBootstrap.GeneralWeight.Main

/-!
# Assembly of `pmix:main` (Theorem PM) and `pmix:dominated` (Corollary PM-S) from proved Lean theorems

Packaging only: every declaration below states a clause of `CFT/modular_bootstrap/paper/positive_mixtures.tex`
in the Lean objects and proves it by citing an existing theorem. No new analysis is in this file.
Each declaration's docstring gives its paper label, its scope, and where its Lean form differs from the TeX.

## Theorem PM (`pmix:main`), positive finite mixtures `M : MixtureData`

* **(1), two-sided `O(1)` law:** `pmix_main_1_two_sided` (`MixtureData.pmix_o1_mixture`), and the
  level clause `pmix_main_1_levels`. The explicit liminf sharpening is `pmix_main_1_liminf`, unconditional: the
  component weak lower bounds `T_weak,i(n) >= T_*(n) + c_0^*(w,Q_i) - o(1)` (the paper's `ctu:c0` with `int:strict-weak`)
  are the general-weight `generalWeight_T_weak_c0_lower` (FIVE-W), consumed through `GeneralWeight.pmix_liminf_unconditional`.
* **(2), duality and attainment:** `pmix_main_2_duality` (`pmix_duality_mixture`, attainment of the
  positive-measure optimum and strong duality in the rebased parameter), `pmix_main_2_weak_eq`
  (`T_weak = T_mix` for all large `n`), and `pmix_main_2_integer` (`int_obstr_a_mixture`: integer optimum,
  integrality gap side conditions on a compact `F`).
  Not in Lean for mixtures: the weak extremal `g_*` with `M[g_*] = 1`, `g_{*,vac} = 0`, `g_* >= 0` on
  `[T_mix, oo)`; that every attaining measure is supported on `{g_* = 0}`; the extension to `F ∪ [tau, oo)`;
  and the linear reserve (`int:reserve`) and exponentially small gap (`int:main`) for general mixtures
  (the gap for the HB sites is `pmix_main_5_integer_gap`).
* **(3), rigidity and clusters (rebased chart only):** `pmix_main_3_vague` (`mixture_near_opt_isVagueLimit`),
  `pmix_main_3_first_node_mass` (`mixture_near_opt_first_node_mass`), and `pmix_main_3_first_atom_window`
  (`sr_single_level_mixture_asym`). The spectral measures are taken in the rebased chart
  `(M.rebase.toSource, c - 12 r_min)`, not in the paper's original chart; the equivalence of the two charts
  (`pmix:rebase` (c)) is `rebase_vague_iff` and is not composed here. The Lean hypotheses for the near-optimal
  sequences are a support condition `ν_j((T_V - eta_j, oo)^c) = 0` with `eta_j = o(n^{1/3})`, which implies the
  paper's gap form `tau_j >= T_* - o(n^{1/3})` once `T_V - T_* = O(1)` (clause (1)).
  The logarithmic first-cluster degeneracy `log D_1(r)` (original chart, explicit constants, not refined to a
  shrinking window) is `MixtureD1.pmix_D1`.
  **Not formalised for mixtures:** `tau_j = T_* + o(n^{1/3})` as a separate clause; no escaping pairing mass;
  the statement that each Airy cluster is a single atom
  (the window mass in `pmix_main_3_first_atom_window` equals the first atomic weight `d_1` only once that holds).
* **(4), two-level Clark boundary: complete, `Mixtures/MixtureClarkAssembly.pmix_main_4_full`** (with the
  Corollary 2.2 packaging `gt_2_4_mixture`, `gt_2_4_moving_lower_mixture`; the first two parts are `pmix_main_4` in
  `Mixtures/MixtureClarkTransport`). The uniform `D_2` lower bound for mixtures (`genlower_two_mixture`, the rebase transport of `genlower_two_src` at the
  original charge as in `ftlfw_hb_mixture`) and the constrained mixed crossing measures with positive mass at `t_1`
  below `A_2^*(A_1)` (`mix_two_level_positive_mass`, from `src_hb_attained` and `src_hb_occupancy` at the Clark datum)
  are proved. The exclusion above `A_2^*(A_1)` (offsets `o(n^{1/3})`, strictly feasible test) is
  `MixtureClarkExclusion.mix_two_level_exclusion` and the vague convergence to the Clark measure is
  `MixtureClarkVague.mix_theorem_two_six` (original chart), `mix_tendsto_atom_weight`; `pmix_main_4_full` assembles all
  four parts for a compact `J` and bounded offsets.
* **(5), intrinsic Hermite--Biehler thresholds:** `pmix_main_5_threshold` (`mix_hb_threshold`, the two-sided
  `o(n^{1/3})` threshold), `pmix_main_5_offset_lower` (`ftlfw_hb_mixture`, the bounded-offset lower bound,
  zero vacuum slack only), `pmix_main_5_weak_inf` (`int_hb_reserve_weak_mixture`, the constrained weak infimum is
  least at `hbB`), `pmix_main_5_reserve` (`int_hb_reserve_lower_mixture`, constrained linear reserve below `B_n`),
  `pmix_main_5_occupancy` (`mix_hb_occupancy`, every prescribed site carries positive mass), and
  `pmix_main_5_integer_gap` (`int_hb_integer_gap_mixture`, integer attainment and the `exp(-L n + O(n^{2/3}))`
  gap). The vague limit `mu_nu -> sum_j omega_j delta_{z_j}` for sequences at `tau_n >= B_n - o(n^{1/3})` is
  `MixtureSpectralVague.mix_hb_vagueLimit` (original chart, `MixHBSequence`). **Not packaged for mixtures:** attainment of
  `B_n` by a crossing measure together with the infinite-order LP limit (the mixture form of `HBLevelStatement` is
  absent; `gt_hb_levels` is for `CommonSource`); the exact common
  positions `dsl:hb-clusters` for mixtures; and the identification of `hbB` with the threshold of the
  lower bound (the Lean bound is stated for every weakly feasible threshold whose test is nonnegative at the
  prescribed sites).

## Corollary PM-S (`pmix:dominated`), finitely atomic Laplace-positive `lambda`

Stated for a `ShiftSource` `src` with `0 < src.zeroMass` (`lambda({0}) > 0`) and `0 < src.ampl x` for `x > 0`,
through `CommonSource.ofCriterion src hZ hA` (`Mixtures/DominatedHB`), at `n' = n`. Covered: the two-sided `O(1)`
law (`pmix_dominated_o1`), duality (`pmix_dominated_duality`), unconditional rigidity at the canonical level
(`pmix_dominated_rigidity`), all HB levels (`pmix_dominated_hb_levels`), the threshold, occupancy and
bounded-offset lower bound. **Not covered:** general (non-atomic) signed `lambda` (the source interface is
finite-indexed), the test class identity and axioms (a) of the Corollary, and the non-HB clauses of the TeX that
need the mixture-level five-term machinery.

Theorem PM (3) has no offset clause in the TeX; the bounded offsets `R_off` of clause (4) are part of
`genlower_two_mixture` and `mix_two_level_positive_mass`. See `FormalResearch/ModularBootstrap/PLAN.md`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real ENNReal
open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Duality
open FormalResearch.ModularBootstrap.Integrality FormalResearch.Special FormalResearch.SignUncertainty
open FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.Upper.Rigidity

namespace FormalResearch.ModularBootstrap.Mixtures

/-! ### Theorem PM (1): two-sided `O(1)` law and sharp liminf -/

/-- **`pmix:main` (1), two-sided bounded remainder** for a positive finite mixture (`pmix:main-o1`, original
charge `c = n`, with `T_mix = T_V` and `T_*(c) = xi_bar c + A_opt c^{1/3}`): for some constants `C_-, C_+ >= 0`
and all large `c`, `T_*(c) - C_- <= T_weak,mix(c) <= T_mix(c) <= T_*(c) + C_+`. Lean form: `pmix_o1_mixture`
(the constants are named `D_m`, `D_p`, and the threshold `c_1` is explicit). -/
theorem pmix_main_1_two_sided (M : MixtureData) :
    ∃ c₁ D_m D_p : ℝ, 0 ≤ D_m ∧ 0 ≤ D_p ∧ ∀ {c : ℝ}, c₁ ≤ c →
      TStar c - D_m ≤ M.toSource.T_weak c ∧ M.toSource.T_weak c ≤ M.toSource.T_V c ∧
        M.toSource.T_V c ≤ TStar c + D_p :=
  M.pmix_o1_mixture

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_1_two_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_1_two_sided

/-- **`pmix:main` (1), every admissible crossing measure has a level near `T_mix`** (paper: every admissible
discrete spectrum has a level `<= T_mix(n)`, hence `<= xi_bar n + A_opt n^{1/3} + C_+`). Lean form: for all large `c`
and every mixed crossing measure `nu` at `c/12`, `nu` does not vanish on `Iio (T_*(c) + D)` (a level strictly below
`T_* + D`; the constant `D` is a separate constant, not `C_+` of the two-sided law). Lean: `pmix_o1_levels_mixture`. -/
theorem pmix_main_1_levels (M : MixtureData) :
    ∃ c₂ D : ℝ, 0 ≤ D ∧ ∀ {c : ℝ}, c₂ ≤ c → ∀ meas : SourceCrossingMeasure M.toSource (c / 12),
      ¬ meas.ν (Iio (TStar c + D)) = 0 :=
  M.pmix_o1_levels_mixture

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_1_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_1_levels

/-- **`pmix:main` (1), sharp liminf** (`pmix:main-liminf`, unconditional). With `c0_i = c_0^*(w, Q_i)`
(`c0StarOf`) and `m0 = min_i (c0_i - 12 xi_bar r_i)`, the liminf of `T_mix(c) - T_*(c)` is at least `m0`. The component
hypothesis `T_weak,i(n) >= T_*(n) + c0_i - o(1)` (the paper's `ctu:c0` with `int:strict-weak`) is the general-weight
lower bound `generalWeight_T_weak_c0_lower` (FIVE-W, mesoscopic-circle route), so no hypothesis remains. The first
conjunct is the eventual two-sided bound `m0 - eps <= T_weak - T_* <= T_V - T_*`; the second is the liminf chain.
Lean: `GeneralWeight.pmix_liminf_unconditional`. -/
theorem pmix_main_1_liminf (M : MixtureData) :
    let c0 : Fin M.s → ℝ := fun i => c0StarOf (M.Q i).w (M.Q i).hw (M.Q i)
    let m0 := Finset.univ.inf' ⟨⟨0, M.hs⟩, Finset.mem_univ _⟩ (fun i => c0 i - 12 * xiBar * M.r i)
    (∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in atTop,
      m0 - ε ≤ M.toSource.T_weak c - TStar c ∧ M.toSource.T_weak c - TStar c ≤ M.toSource.T_V c - TStar c) ∧
    (m0 ≤ Filter.liminf (fun c : ℝ => M.toSource.T_weak c - TStar c) atTop ∧
      Filter.liminf (fun c : ℝ => M.toSource.T_weak c - TStar c) atTop ≤
        Filter.liminf (fun c : ℝ => M.toSource.T_V c - TStar c) atTop) :=
  GeneralWeight.pmix_liminf_unconditional M

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_1_liminf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_1_liminf

/-! ### Theorem PM (2): duality, attainment, weak = strict, integer side -/

/-- **`pmix:main` (2), strong duality and attainment for a positive mixture** (rebased parameter for the LP
bundle). For `c` above the rebased charge bound: `0 < T_weak(c) <= T_mix(c)`, the strict test class is nonempty,
and the positive-measure optimum is attained: `T_mix(c)` is the greatest `tau > 0` carrying a mixed crossing measure
supported on `[tau, oo)`. The infinite-order LP limit and the finite-order infima `inf_P T_{mix,P}` are in the
`DualityBundleS` of the rebased common source (the `Nonempty` conjunct). Lean: `pmix_duality_mixture`.
Not stated here: the weak extremal `g_*` and the attaining-measure support `{g_* = 0}` (see the module docstring). -/
theorem pmix_main_2_duality (M : MixtureData) :
    ∃ (i₀ : Fin M.s) (hi₀ : M.rebase.r i₀ = 0),
      ∀ {cTilde : ℝ}, 12 * (M.rebase.commonSource hi₀).a₀ ≤ cTilde - 12 * M.rmin →
        Nonempty (DualityBundleS (M.rebase.commonSource hi₀) (cTilde - 12 * M.rmin)) ∧
        0 < M.toSource.T_weak cTilde ∧
        M.toSource.T_weak cTilde ≤ M.toSource.T_V cTilde ∧
        (∃ T : ℝ, 0 < T ∧ ∃ g, M.toSource.IsFeasible (cTilde / 12) T g) ∧
        IsGreatest {τ : ℝ | 0 < τ ∧ ∃ meas : SourceCrossingMeasure M.toSource (cTilde / 12),
          meas.ν (Ici τ)ᶜ = 0} (M.toSource.T_V cTilde) :=
  pmix_duality_mixture M

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_2_duality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_2_duality

/-- **`pmix:main` (2), weak equals strict threshold for all large `n`** (`T_weak,mix(n) = T_mix(n)`, the
`pmix:main-dual` display, weak-infimum part). Proved from the common-source statement `src_T_weak_eq_T_V` for the
rebased mixture, transported back by `rebase_T_weak` and `rebase_T_V` (the thresholds are invariant under
`pmix:rebase`). -/
theorem pmix_main_2_weak_eq (M : MixtureData) :
    ∀ᶠ c : ℝ in atTop, M.toSource.T_weak c = M.toSource.T_V c := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  have h := (tendsto_sub_const_atTop (12 * M.rmin)).eventually
    (src_T_weak_eq_T_V (M.rebase.commonSource hi₀))
  filter_upwards [h] with c hc
  rw [← M.rebase_T_weak c, ← M.rebase_T_V c]
  exact hc

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_2_weak_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_2_weak_eq

/-- **`pmix:main` (2), integer side for a compact prescribed set `F ⊂ (0, oo)`** (`int:obstr` for mixtures): for
every `cTilde` with `0 < cTilde - 12 r_min` and `12 Smax <= cTilde - 12 r_min` (rebased charge), the integer threshold is
positive and at most the constrained threshold; the integer gap set attains its integer threshold as greatest element;
and the integer-versus-real optimum dichotomy holds (equality of the integer and real `Delta` iff an integer counting
attaining measure exists, strict inequality iff none does). Lean: `int_obstr_a_mixture`. This is the integer-optimum
attainment part of (2); the linear reserve and exponentially small gap for general (non-HB) compact `F` are not
packaged here. -/
theorem pmix_main_2_integer (M : MixtureData) {cTilde : ℝ}
    (hc_pos : 0 < cTilde - 12 * M.rmin) (hc : 12 * M.rebase.Smax ≤ cTilde - 12 * M.rmin)
    {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0)
    (hneZ : (constrainedIntGapsS M.toSource cTilde F).Nonempty) :
    (0 < constrainedIntThresholdS M.toSource cTilde F ∧
      constrainedIntThresholdS M.toSource cTilde F ≤ constrainedThresholdS M.toSource cTilde F ∧
      0 < M.toSource.T_V cTilde) ∧
    IsGreatest (constrainedIntGapsS M.toSource cTilde F)
      (constrainedIntThresholdS M.toSource cTilde F) ∧
    ((constrainedDeltaBestIntS M.toSource cTilde F = constrainedDeltaBestS M.toSource cTilde F) ↔
      ∃ meas : SourceCrossingMeasure M.toSource (cTilde / 12),
        meas.ν (F ∪ Ici (constrainedThresholdS M.toSource cTilde F))ᶜ = 0 ∧
        IsIntegerCounting meas.ν) ∧
    ((constrainedDeltaBestIntS M.toSource cTilde F < constrainedDeltaBestS M.toSource cTilde F) ↔
      ∀ meas : SourceCrossingMeasure M.toSource (cTilde / 12),
        meas.ν (F ∪ Ici (constrainedThresholdS M.toSource cTilde F))ᶜ = 0 →
        ¬ IsIntegerCounting meas.ν) :=
  int_obstr_a_mixture M hc_pos hc hFc hF hneZ

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_2_integer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_2_integer

/-! ### Theorem PM (3): rigidity and clusters (rebased chart) -/

/-- **`pmix:main` (3), vague limit of near-optimal mixed crossing measures** (paper: `mu_nu_j -> mu_A` vaguely for
`tau_j >= T_*(n_j) - o(n_j^{1/3})`). Lean form, in the **rebased chart** `(M.rebase.toSource, c - 12 r_min)`:
for charges `c_j -> oo` and mixed crossing measures `nu_j` at `c_j/12` with
`nu_j((T_mix(c_j) - eta_j, oo)^c) = 0`, `eta_j = o(c_j^{1/3})`, the pushforwards of `nu_j` converge vaguely to
`airyMeasure`. The original-chart statement is not composed here (`pmix:rebase` (c), `rebase_vague_iff`).
Lean: `mixture_near_opt_isVagueLimit`. -/
theorem pmix_main_3_vague (M : MixtureData) {c η : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {ν_seq : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12),
      ν_seq n = meas.ν ∧ meas.ν (Ici (M.toSource.T_V (c n) - η n))ᶜ = 0) :
    IsVagueLimit atTop
      (fun n => spectralMeasureSrc M.rebase.toSource (c n - 12 * M.rmin) (ν_seq n)) airyMeasure :=
  mixture_near_opt_isVagueLimit M hc hη_o hν

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_3_vague' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_3_vague

/-- **`pmix:main` (3), first Airy node carries mass `Ai'(a_1)^{-2}` in a fixed window** (rebased chart, same
hypotheses as `pmix_main_3_vague`, window radius `0 < r < |a_1 - a_2|`, open and closed window). Lean:
`mixture_near_opt_first_node_mass`. This is the first-cluster part of (3); "no escaping pairing mass" is not stated. -/
theorem pmix_main_3_first_node_mass (M : MixtureData) {c η : ℕ → ℝ}
    (hc : Tendsto c atTop atTop)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {ν_seq : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12),
      ν_seq n = meas.ν ∧ meas.ν (Ici (M.toSource.T_V (c n) - η n))ᶜ = 0)
    {r : ℝ} (hr : 0 < r) (hr_sep : r < |airyZero 1 - airyZero 2|) :
    Tendsto (fun n => (spectralMeasureSrc M.rebase.toSource (c n - 12 * M.rmin) (ν_seq n)
        (Ioo (airyZero 1 - r) (airyZero 1 + r))).toReal) atTop (𝓝 (airyNodeWeight 0)) ∧
    Tendsto (fun n => (spectralMeasureSrc M.rebase.toSource (c n - 12 * M.rmin) (ν_seq n)
        (Icc (airyZero 1 - r) (airyZero 1 + r))).toReal) atTop (𝓝 (airyNodeWeight 0)) :=
  mixture_near_opt_first_node_mass M hc hη_o hν hr hr_sep

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_3_first_node_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_3_first_node_mass

/-- **`pmix:main` (3), first-cluster window mass asymptotic for attaining (and near-attaining) measures**
(`dsl:d1-asym` / `dsl:near-opt-mass` for mixtures, rebased-free original parameter). For `0 < r < |a_1 - a_2|` and
`gamma > 2 pi r / (3 beta)`, with `0 <= eta_n <= exp(-gamma c_n^{1/3})`, the normalised mass of the window
`|u_n(t) - a_1| < r` is asymptotically `1` times the prefactor
`2 sqrt(xi_*) (2 xi_*)^{w-1} A(xi_*) / (sqrt 3 beta Ai'(a_1)^2) n^{-1/6} exp[(2/3) arsinh(1) n + (2 pi |a_1|/(3 beta)) n^{1/3}
+ (pi/xi_*)(T_mix(n) - T_*(n))]`. Attaining measures are the case `eta = 0` (support in `Ici T_V`).
Lean: `sr_single_level_mixture_asym`. Differences from the TeX display `dsl:d1-asym`: the TeX states the atomic weight
`d_1(nu_*)` of the first atom, which equals this window mass only once each cluster is a single atom (not packaged); the
TeX's `b_n = T_mix - T_*` in the exponent is `T_V - TStar` here. -/
theorem pmix_main_3_first_atom_window (M : MixtureData) {r γ : ℝ}
    (hr : 0 < r) (hr_sep : r < |airyZero 1 - airyZero 2|)
    (hγ : 2 * Real.pi * r / (3 * betaTip) < γ)
    {c η : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hη : ∀ᶠ n in atTop, 0 ≤ η n ∧ η n ≤ Real.exp (-γ * (c n) ^ ((1 : ℝ) / 3)))
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ m : SourceCrossingMeasure M.toSource (c n / 12),
      ν n = m.ν ∧ m.ν (Ici (M.toSource.T_V (c n) - η n))ᶜ = 0) :
    Tendsto (fun n => (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal /
        (2 * Real.sqrt xiStar * (2 * xiStar) ^ (M.w - 1) * M.toSource.ampl xiStar /
          (Real.sqrt 3 * betaTip) * airyNodeWeight 0 * (c n) ^ (-(1 / 6 : ℝ)) *
          Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n +
            (2 * Real.pi * |airyZero 1| / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
            (Real.pi / xiStar) * (M.toSource.T_V (c n) - TStar (c n)))))
      atTop (𝓝 1) :=
  sr_single_level_mixture_asym M hr hr_sep hγ hc hη ν hν

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_3_first_atom_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_3_first_atom_window

/-! ### Theorem PM (5): intrinsic Hermite--Biehler thresholds -/

/-- **`pmix:main` (5), threshold** for a strict Hermite--Biehler datum `D` (its terminal zero `D.tm` is `z_{m_0}`)
and prescribed sites `F` with `o(n^{1/3})` offsets: for every `eps > 0`, eventually
`xi_bar n - c_* z_{m_0} n^{1/3} - eps n^{1/3} <= B_n <= xi_bar n - c_* z_{m_0} n^{1/3} + eps n^{1/3}`, where
`B_n = M.hbB D F n` is the terminal threshold. This is `B_n = xi_bar n - c_* z_{m_0} n^{1/3} + o(n^{1/3})`.
Lean: `mix_hb_threshold` (through `pmix:rebase`). -/
theorem pmix_main_5_threshold (M : MixtureData) (D : ShellHBData) (F : HBSiteFamily D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c : ℝ in atTop, levelTime (-cStar * D.tm - ε) c ≤ M.hbB D F c ∧
      M.hbB D F c ≤ levelTime (-cStar * D.tm + ε) c :=
  mix_hb_threshold M D F hε

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_5_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_5_threshold

/-- **`pmix:main` (5), bounded-offset lower bound** (paper: `B_n >= xi_bar n - c_* z_{m_0} n^{1/3} - D_-` for offsets
`|r_{j,n}| <= R_off`). Lean form: there are `C_star, D_minus` such that for `c >= C_star`, every threshold `T` and
every weakly feasible test `g` of the mixture at `c/12` that is nonnegative at the prescribed points `t_s` (with
`|t_s - (xi_bar c - c_* c^{1/3} s)| <= R_off`) satisfies `T >= xi_bar c - c_* z_{m_0} c^{1/3} - D_minus`. Lean:
`ftlfw_hb_mixture`. Two differences from the TeX: the bound is stated for every such `T` rather than for `B_n` by name
(the identification of `hbB` with such a `T` is not stated here), and the vacuum slack `C_vac > 0` is not covered. -/
theorem pmix_main_5_offset_lower (M : MixtureData) (D : ShellHBData) {R_off : ℝ} (hR_off : 0 ≤ R_off) :
    ∃ C_star D_minus : ℝ, ∀ c : ℝ, C_star ≤ c → ∀ (T : ℝ) (g t : ℝ → ℝ),
      (∀ s ∈ D.S.erase D.tm,
        |t s - (xiBar * c - cStar * c ^ (1 / 3 : ℝ) * s)| ≤ R_off ∧ 0 ≤ g (t s)) →
      M.toSource.IsWeaklyFeasible (c / 12) T g →
      xiBar * c + cStar * |D.tm| * c ^ (1 / 3 : ℝ) - D_minus ≤ T :=
  ftlfw_hb_mixture M D hR_off

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_5_offset_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_5_offset_lower

/-- **`pmix:main` (5), constrained weak infimum is attained at `B_n`**: eventually, `B_n = M.hbB D F c` is the least
`tau` for which some test `g` in the mixture test class at `c/12` is nonzero, nonnegative on the prescribed sites and on
`[tau, oo)`, with `g_vac >= 0`. Lean: `int_hb_reserve_weak_mixture`. The paper's "equals the infinite-order LP limit and
the constrained weak infimum" is only the weak-infimum part here. -/
theorem pmix_main_5_weak_inf (M : MixtureData) (D : ShellHBData) (F : HBSiteFamily D) :
    ∀ᶠ c : ℝ in atTop, IsLeast
      {τ : ℝ | ∃ g : ℝ → ℝ, TestClass M.toSource (c / 12) g ∧ (∃ t ≥ 0, g t ≠ 0) ∧
        (∀ t ∈ hbSiteSet D (F.s c) ∪ Ici τ, 0 ≤ g t) ∧ 0 ≤ M.toSource.gVac (c / 12) g}
      (M.hbB D F c) :=
  int_hb_reserve_weak_mixture M D F

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_reserve_weak_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_reserve_weak_mixture

/-- **`pmix:main` (5), constrained linear reserve below `B_n`** (`int:hb-reserve` for mixtures; Lean form): for
`0 < eps < 1` and `H = o(c^{1/3})`, eventually every `eta` with `0 < eta <= H(c)` and every test `g` that is nonnegative
on the prescribed sites and on `[B_n - eta, oo)` satisfies `(1 - eps) kappa c^{-1/3} eta g_norm <= int g V`. The TeX display
`int:hb-reserve` was not compared line by line with this statement. Lean: `int_hb_reserve_lower_mixture`. -/
theorem pmix_main_5_reserve (M : MixtureData) (D : ShellHBData) (F : HBSiteFamily D) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {H : ℝ → ℝ}
    (hHo : H =o[atTop] fun c : ℝ => c ^ ((1 : ℝ) / 3)) :
    ∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c → ∀ g : ℝ → ℝ, TestClass M.toSource (c / 12) g →
      (∃ t ≥ 0, g t ≠ 0) → (∀ z ∈ D.S, z ≠ D.tm → 0 ≤ g (F.s c z)) →
      (∀ t, M.hbB D F c - η ≤ t → 0 ≤ g t) →
      (1 - ε) * hbKappa D * c ^ (-(1 / 3 : ℝ)) * η * M.toSource.cardyNorm (c / 12) g ≤
        ∫ t in Ioi (0 : ℝ), g t * M.toSource.cardyV (c / 12) t :=
  int_hb_reserve_lower_mixture M D F hε0 hε1 hHo

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_reserve_lower_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_reserve_lower_mixture

/-- **`pmix:main` (5), occupancy** (paper: along any mixed crossing measures on the prescribed sites together with
`[tau_n, oo)` with `tau_n >= B_n - o(n^{1/3})`, every prescribed site carries positive mass for large `n`). Lean form
through the sequence structure `MixHBSequence` (and its
`s_asymp` field the prescribed-site asymptotics). Its `tau_lower` field gives `tau_n >= xi_bar n - c_* z_{m_0} n^{1/3} - o(n^{1/3})`,
which is `B_n - o(n^{1/3})` by `pmix_main_5_threshold`. Lean: `mix_hb_occupancy`. The vague limit to `sum_j omega_j delta_{z_j}` in the
paper's same clause is not packaged. -/
theorem pmix_main_5_occupancy (M : MixtureData) (D : ShellHBData) (S : MixHBSequence M D) {z : ℝ}
    (hz : z ∈ D.S) (hzt : z ≠ D.tm) : ∀ᶠ j in atTop, 0 < (S.meas j).ν {S.s j z} :=
  mix_hb_occupancy M D S hz hzt

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_5_occupancy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_5_occupancy

/-- **`pmix:main` (5), integer threshold and gap** (`int:hb-integer`, mixture form; the exponent in the TeX is
`exp[-L(xi_*) n + O(n^{2/3})]`): for each strict HB datum and prescribed sites, eventually the integer optimum is
attained at the integer threshold `B_n^Z`, and `0 <= B_n - B_n^Z <= exp(-L n + C_1 n^{2/3})`. Lean:
`int_hb_integer_gap_mixture`. -/
theorem pmix_main_5_integer_gap (M : MixtureData) (D : ShellHBData) (F : HBSiteFamily D) :
    ∃ C₁ : ℝ, ∀ᶠ c : ℝ in atTop,
      IsGreatest (constrainedIntGapsS M.toSource c (hbSiteSet D (F.s c))) (M.hbIntThreshold D F c) ∧
      0 ≤ M.hbB D F c - M.hbIntThreshold D F c ∧
      M.hbB D F c - M.hbIntThreshold D F c ≤ Real.exp (-intL * c + C₁ * c ^ ((2 : ℝ) / 3)) :=
  int_hb_integer_gap_mixture M D F

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_integer_gap_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_integer_gap_mixture

/-! ### Corollary PM-S (`pmix:dominated`): finitely atomic Laplace-positive `lambda`, `n' = n` -/

/-- **`pmix:dominated` (b), two-sided `O(1)` law** for the common source of a finitely atomic `src` with
`0 < src.zeroMass` and `0 < src.ampl x` for `x > 0`. Lean: `pmix_o1_common` for `CommonSource.ofCriterion`. -/
theorem pmix_dominated_o1 (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) :
    ∃ c₁ D_m D_p : ℝ, 0 ≤ D_m ∧ 0 ≤ D_p ∧ ∀ {c : ℝ}, c₁ ≤ c →
      TStar c - D_m ≤ src.T_weak c ∧ src.T_weak c ≤ src.T_V c ∧ src.T_V c ≤ TStar c + D_p := by
  obtain ⟨c₁, D_m, D_p, hDm, hDp, -, h⟩ := pmix_o1_common (CommonSource.ofCriterion src hZ hA)
  exact ⟨c₁, D_m, D_p, hDm, hDp, fun {c} hc => ⟨(h hc).1, (h hc).2.1, (h hc).2.2.1⟩⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_dominated_o1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_dominated_o1

/-- **`pmix:dominated` (a, b), strong duality and attainment** for the common source of `src`: for every charge above
the source's charge bound, the duality bundle (strong duality, primal and LP limits, attainment) holds. Lean:
`pmix_duality_common`. The test-class identity and axioms (a) of the Corollary are not restated here. -/
theorem pmix_dominated_duality (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) :
    ∃ a₀ : ℝ, ∀ {cTilde : ℝ}, 12 * a₀ ≤ cTilde →
      Nonempty (DualityBundleS (CommonSource.ofCriterion src hZ hA) cTilde) := by
  refine ⟨(CommonSource.ofCriterion src hZ hA).a₀, fun {cTilde} hc => ?_⟩
  exact pmix_duality_common (CommonSource.ofCriterion src hZ hA) hc

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_dominated_duality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_dominated_duality

/-- **`pmix:dominated` (c), unconditional rigidity at the canonical level** (`pmix:rigidity` (a) for the common source of
`src`): for every sufficiently large `c_j -> oo` there is an optimal crossing sequence whose gaps are `T_V(c_j)`, with both
`Sigma_0` and `Sigma` conclusions (vague limit to the Airy measure, no escaping mass). Lean: `src_sigma_unconditional`. -/
theorem pmix_dominated_rigidity (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) :
    ∃ c₀ : ℝ, 12 * (CommonSource.ofCriterion src hZ hA).a₀ ≤ c₀ ∧
      ∀ cSeq : ℕ → ℝ, Tendsto cSeq atTop atTop → (∀ j, c₀ ≤ cSeq j) →
        ∃ S : SourceCrossingSequence (CommonSource.ofCriterion src hZ hA), S.c = cSeq ∧
          (∀ j, S.τ j = src.T_V (cSeq j)) ∧
          (∀ j, ∀ ε : ℝ, 0 < ε → 0 < (S.meas j).ν (Iio (S.τ j + ε))) ∧
          SigmaZeroConclusion S.c S.τ S.μS ∧ SigmaConclusion S.μS :=
  src_sigma_unconditional (CommonSource.ofCriterion src hZ hA)

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_dominated_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_dominated_rigidity

/-- **`pmix:dominated` (c), all fixed Hermite--Biehler levels** (threshold, reserve, clusters and rigidity conclusions of
`gt:hb` for the common source of `src`, at every strict datum `D` and prescribed sites `F`). Lean: `gt_hb_levels`. -/
theorem pmix_dominated_hb_levels (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) (D : ShellHBData) (F : HBSiteFamily D) :
    HBLevelStatement (CommonSource.ofCriterion src hZ hA) D F :=
  gt_hb_levels _ D F

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_dominated_hb_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_dominated_hb_levels

/-- **`pmix:dominated` (c), threshold** (`B_n = xi_bar n - c_* z_{m_0} n^{1/3} + o(n^{1/3})`). Lean: `dominated_hb_threshold`. -/
theorem pmix_dominated_threshold (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) (D : ShellHBData) (F : HBSiteFamily D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c : ℝ in atTop, levelTime (-cStar * D.tm - ε) c ≤ constrainedThresholdS src c (hbSiteSet D (F.s c)) ∧
      constrainedThresholdS src c (hbSiteSet D (F.s c)) ≤ levelTime (-cStar * D.tm + ε) c :=
  dominated_hb_threshold src hZ hA D F hε

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_dominated_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_dominated_threshold

/-- **`pmix:dominated` (c), occupancy** (every prescribed site carries positive mass along a `DomHBSequence`).
Lean: `dominated_hb_occupancy`. -/
theorem pmix_dominated_occupancy (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) (D : ShellHBData) (S : DomHBSequence src D) {z : ℝ}
    (hz : z ∈ D.S) (hzt : z ≠ D.tm) : ∀ᶠ j in atTop, 0 < (S.meas j).ν {S.s j z} :=
  dominated_hb_occupancy src hZ hA D S hz hzt

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_dominated_occupancy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_dominated_occupancy

/-- **`pmix:dominated` (c), bounded-offset lower bound** (`wone:ftlfw` at every strict HB level, zero vacuum slack).
Lean: `dominated_ftlfw_hb`. -/
theorem pmix_dominated_offset_lower (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) (D : ShellHBData) {R_off : ℝ} (hR_off : 0 ≤ R_off) :
    ∃ C_star D_minus : ℝ, ∀ c' : ℝ, C_star ≤ c' → ∀ (T : ℝ) (g t : ℝ → ℝ),
      (∀ s ∈ D.S.erase D.tm,
        |t s - (xiBar * c' - cStar * c' ^ (1 / 3 : ℝ) * s)| ≤ R_off ∧ 0 ≤ g (t s)) →
      src.IsWeaklyFeasible (c' / 12) T g →
      xiBar * c' + cStar * |D.tm| * c' ^ (1 / 3 : ℝ) - D_minus ≤ T :=
  dominated_ftlfw_hb src hZ hA D hR_off

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_dominated_offset_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_dominated_offset_lower

end FormalResearch.ModularBootstrap.Mixtures
