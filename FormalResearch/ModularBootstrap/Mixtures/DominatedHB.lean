module

public import FormalResearch.ModularBootstrap.Mixtures.FloorSufficiency
public import FormalResearch.ModularBootstrap.Mixtures.MixtureHB

/-!
# `pmix:dominated` (Corollary PM-S (c)) for atomic Laplace-positive sources: the HB conclusions of `pmix:rigidity`(c)

`positive_mixtures.tex`, Corollary PM-S (`pmix:dominated`) (c): all threshold and spectral-rigidity conclusions of
`pmix:rigidity` (here the intrinsic Hermite-Biehler clause (c)) for a Laplace-positive source, with `n' = n` (no
rebasing).  Scope: **atomic** signed shift measures `λ = ∑ coef_i δ_{shift_i}` (`ShiftSource`) with the criterion
`(ds:uniform-floor)`, `λ({0}) > 0` and `A(x) > 0` for `x > 0`.  By `pmix:floor-criterion`
(`CommonSource.ofCriterion`, `FloorSufficiency`) such a source is a `CommonSource` with `.src = src`, so the
`CommonSource` theorems apply with no further work; this file states them for `src` itself.  A general compact
signed measure `λ` (with a continuous part) is not covered: see the plan note on `ShiftSource`.

* `dominated_hb_threshold` (`src_hb_threshold`), `dominated_hb_occupancy` (`src_hb_occupancy`, tail form),
  `dominated_ftlfw_hb` (`ftlfw_hb_commonSource`): conclusions in terms of `src`.
* The sharp reserve statements `int_hb_reserve_*` of `Integrality/HBReserve*` apply with
  `C := CommonSource.ofCriterion src hZ hA` (`HBSiteFamily.B_ofCriterion`: `F.B C c` is `constrainedThresholdS src c ...`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.TwoLevel
  FormalResearch.ModularBootstrap.Crossing FormalResearch.SignUncertainty

namespace HBSiteFamily

variable {D : ShellHBData} (F : HBSiteFamily D) (src : ShiftSource) (hZ : 0 < src.zeroMass)
  (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x)

/-- The maximal terminal threshold of the common source of a Laplace-positive atomic source is the constrained
threshold of `src`. -/
lemma B_ofCriterion (c : ℝ) :
    F.B (CommonSource.ofCriterion src hZ hA) c = constrainedThresholdS src c (hbSiteSet D (F.s c)) := rfl

end HBSiteFamily

/-- **`pmix:dominated` (c), threshold** (atomic Laplace-positive source `src`, `n' = n`): `B_n = ξ̄ n - c_* z_{m_0} n^{1/3}
+ o(n^{1/3})` for `B_n = T(n; s_1,…,s_{m_0-1})` with `o(n^{1/3})` prescribed offsets. -/
theorem dominated_hb_threshold (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) (D : ShellHBData) (F : HBSiteFamily D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c : ℝ in atTop, levelTime (-cStar * D.tm - ε) c ≤ constrainedThresholdS src c (hbSiteSet D (F.s c)) ∧
      constrainedThresholdS src c (hbSiteSet D (F.s c)) ≤ levelTime (-cStar * D.tm + ε) c :=
  src_hb_threshold (CommonSource.ofCriterion src hZ hA) D F hε

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.dominated_hb_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dominated_hb_threshold

/-- A sequence of crossing measures `ν_j` of an atomic source at charges `c_j → ∞` on `{s_{j,z}} ∪ [τ_j, ∞)` at
prescribed Hermite-Biehler sites (as `MixHBSequence`, without a charge bound). -/
structure DomHBSequence (src : ShiftSource) (D : ShellHBData) where
  c : ℕ → ℝ
  meas : ∀ j, SourceCrossingMeasure src (c j / 12)
  s : ℕ → ℝ → ℝ
  τ : ℕ → ℝ
  tendsto_c : Tendsto c atTop atTop
  c_pos : ∀ j, 0 < c j
  s_pos : ∀ j, ∀ z ∈ D.S, z ≠ D.tm → 0 < s j z
  τ_pos : ∀ j, 0 < τ j
  supp : ∀ j, (meas j).ν (hbSiteSet D (s j) ∪ Ici (τ j))ᶜ = 0
  s_asymp : ∀ z ∈ D.S, z ≠ D.tm → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
    |s j z - levelTime (-cStar * z) (c j)| ≤ ε * (c j) ^ ((1 : ℝ) / 3)
  τ_lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, levelTime (-cStar * D.tm - ε) (c j) ≤ τ j

/-- **`pmix:dominated` (c), occupancy** (atomic Laplace-positive source, `n' = n`): along such a sequence every
prescribed site carries positive `ν_j`-mass for all large `j`. -/
theorem dominated_hb_occupancy (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) (D : ShellHBData) (S : DomHBSequence src D) {z : ℝ}
    (hz : z ∈ D.S) (hzt : z ≠ D.tm) : ∀ᶠ j in atTop, 0 < (S.meas j).ν {S.s j z} := by
  set C := CommonSource.ofCriterion src hZ hA with hC
  obtain ⟨N, hN⟩ := eventually_atTop.1 (S.tendsto_c.eventually_ge_atTop (12 * C.a₀))
  let T : SrcHBSequence C D :=
    { c := fun j => S.c (j + N)
      meas := fun j => S.meas (j + N)
      s := fun j z => S.s (j + N) z
      τ := fun j => S.τ (j + N)
      tendsto_c := S.tendsto_c.comp (tendsto_add_atTop_nat N)
      c_pos := fun j => S.c_pos (j + N)
      shift_le := fun j => hN (j + N) (by omega)
      s_pos := fun j => S.s_pos (j + N)
      τ_pos := fun j => S.τ_pos (j + N)
      supp := fun j => S.supp (j + N)
      s_asymp := fun z hz hzt ε hε => (tendsto_add_atTop_nat N).eventually (S.s_asymp z hz hzt ε hε)
      τ_lower := fun ε hε => (tendsto_add_atTop_nat N).eventually (S.τ_lower ε hε) }
  exact eventually_of_add_nat (P := fun j => 0 < (S.meas j).ν {S.s j z}) N
    (src_hb_occupancy C D T hz hzt)

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.dominated_hb_occupancy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dominated_hb_occupancy

/-- **`pmix:dominated` (c), bounded-offset lower bound** (atomic Laplace-positive source, `n' = n`): `wone:ftlfw` at
every strict Hermite-Biehler level `D`, zero vacuum slack. -/
theorem dominated_ftlfw_hb (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) (D : ShellHBData) {R_off : ℝ} (hR_off : 0 ≤ R_off) :
    ∃ C_star D_minus : ℝ, ∀ c' : ℝ, C_star ≤ c' → ∀ (T : ℝ) (g t : ℝ → ℝ),
      (∀ s ∈ D.S.erase D.tm,
        |t s - (xiBar * c' - cStar * c' ^ (1 / 3 : ℝ) * s)| ≤ R_off ∧ 0 ≤ g (t s)) →
      src.IsWeaklyFeasible (c' / 12) T g →
      xiBar * c' + cStar * |D.tm| * c' ^ (1 / 3 : ℝ) - D_minus ≤ T :=
  ftlfw_hb_commonSource (CommonSource.ofCriterion src hZ hA) D hR_off

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.dominated_ftlfw_hb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dominated_ftlfw_hb

end FormalResearch.ModularBootstrap.Mixtures
