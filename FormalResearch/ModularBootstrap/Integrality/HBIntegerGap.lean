module

public import FormalResearch.ModularBootstrap.Integrality.HBIntegerConstruct
public import FormalResearch.ModularBootstrap.Integrality.IntegerObstructionSrc

/-!
# The integer terminal threshold at the prescribed sites (`int:hb-integer`)

`integrality.tex`, Theorem INT-3HB (`int:hb-integer`): for the fixed vacuum data, the fixed
Hermite--Biehler pair and the prescribed sites `F_n`, let `B_n^ℤ` be the supremal terminal threshold of a
locally finite crossing measure with positive integer atomic weights on `F_n ∪ [τ, ∞)` (the sites are not
moved).  For large `n`,
`0 ≤ B_n - B_n^ℤ ≤ exp(-L(ξ_*) n + C n^{2/3})`; the integer optimum is attained; every prescribed site has
mass at least `1` in the near-attaining spectra constructed and in every optimiser.

* `hbIntGaps`, `hbIntThreshold`: the set of integer gaps and `B_n^ℤ = sup` of it (`constrainedIntThresholdS`
  of the source `C.src` at the sites `F.s c`).  Non-junk: for large `c` the set is nonempty, bounded above and
  the supremum is attained (`int_hb_integer_gap`, `IsGreatest`).
* `int_hb_integer_gap`: the gap bound, for every strict level and every `CommonSource`.
* `int_hb_integer_gap_fixedWeight`: the fixed-weight case `(H_w)` (`fixedWeightCommonSource`).
* `int_hb_integer_optimiser`: attainment (`int_obstr_a_src`) and positive mass at every prescribed site, in
  the integer optimiser and in every crossing measure carried by the sites and `[B_n^ℤ, ∞)`.

**Scope.**  Not covered: the cluster-mass equivalents and the exponential concentration at the HB nodes
(PA2: `dsl:hb-mass`, `dsl:one-level-clusters`).  The constant `C` is existential, as in the paper.

All statements are **proved**.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.SignUncertainty
open FormalResearch.ModularBootstrap.FixedWeight

/-- The integer terminal gaps at the prescribed Hermite--Biehler sites (`int:hb-integer`): the `τ > 0` for
which a locally finite crossing measure with integer atomic weights, carried by `F_n ∪ [τ, ∞)`, exists
(`F_n` = `hbSiteSet D (F.s c)`, sites fixed, charge `c̃ = c`). -/
def hbIntGaps (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) (c : ℝ) : Set ℝ :=
  constrainedIntGapsS C.src c (hbSiteSet D (F.s c))

/-- **The integer terminal threshold `B_n^ℤ`** (`int:hb-integer`): the supremal terminal threshold of a
locally finite crossing measure with integer atomic weights on `F_n ∪ [τ, ∞)`, the sites fixed.  Junk
value `0` if the gap set is empty or unbounded; `int_hb_integer_gap` shows that for large `c` the set is
nonempty, bounded above, and the supremum is attained. -/
noncomputable def hbIntThreshold (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) (c : ℝ) : ℝ :=
  constrainedIntThresholdS C.src c (hbSiteSet D (F.s c))

/-- The common core of the gap theorems: for large `c`, with `η = exp(-L c + C₁ c^{2/3}) ≤ 1`, the integer
threshold is attained, positive, at most `B(c)` and at least `B(c) - η`. -/
theorem hb_integer_gap_core (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) :
    ∃ C₁ : ℝ, ∀ᶠ c : ℝ in atTop,
      IsGreatest (hbIntGaps C D F c) (hbIntThreshold C D F c) ∧ 0 < hbIntThreshold C D F c ∧
      hbIntThreshold C D F c ≤ F.B C c ∧
      F.B C c - Real.exp (-intL * c + C₁ * c ^ ((2 : ℝ) / 3)) ≤ hbIntThreshold C D F c ∧
      Real.exp (-intL * c + C₁ * c ^ ((2 : ℝ) / 3)) ≤ 1 := by
  obtain ⟨C₁, h⟩ := hb_integer_near_attaining C D F
  refine ⟨C₁, ?_⟩
  filter_upwards [h, F.eventually_pos, eventually_ge_atTop (12 * C.a₀)] with c hc hpos hca
  obtain ⟨hTpos, hη1, meas, hsupp, hint, -⟩ := hc
  have hgap : F.B C c - Real.exp (-intL * c + C₁ * c ^ ((2 : ℝ) / 3)) ∈ hbIntGaps C D F c :=
    ⟨hTpos, meas, hsupp, hint⟩
  have hF : hbSiteSet D (F.s c) ⊆ Ioi 0 := by
    rintro y ⟨z, ⟨hz, hzt⟩, rfl⟩
    exact hpos z hz hzt
  obtain ⟨⟨hZpos, hZle, -⟩, hgreat, -, -⟩ := int_obstr_a_src C hca (F := hbSiteSet D (F.s c))
    (hbSiteSet_finite D _).isCompact hF ⟨_, hgap⟩
  exact ⟨hgreat, hZpos, hZle, hgreat.2 hgap, hη1⟩

/-- **Theorem INT-3HB (`int:hb-integer`), gap bound** (every strict Hermite--Biehler level `D`, every
`CommonSource`, sites `F.s c`).  There is `C₁` such that for all large `c`, the integer terminal threshold
`B^ℤ = hbIntThreshold` is attained (so the gap set is nonempty and bounded above, and `B^ℤ` is not a junk
value) and
`0 ≤ B(c) - B^ℤ ≤ exp(-L(ξ_*) c + C₁ c^{2/3})`, `L(ξ_*) = intL = (2/3) arsinh 1`. -/
theorem int_hb_integer_gap (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) :
    ∃ C₁ : ℝ, ∀ᶠ c : ℝ in atTop,
      IsGreatest (hbIntGaps C D F c) (hbIntThreshold C D F c) ∧
      0 ≤ F.B C c - hbIntThreshold C D F c ∧
      F.B C c - hbIntThreshold C D F c ≤ Real.exp (-intL * c + C₁ * c ^ ((2 : ℝ) / 3)) := by
  obtain ⟨C₁, h⟩ := hb_integer_gap_core C D F
  refine ⟨C₁, ?_⟩
  filter_upwards [h] with c hc
  obtain ⟨hgreat, -, hle, hge, -⟩ := hc
  exact ⟨hgreat, by linarith, by linarith⟩

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_integer_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_integer_gap

/-- **Theorem INT-3HB (`int:hb-integer`), fixed weight `(H_w)`**: the gap bound for the fixed-weight
`CommonSource` of a problem (`fixedWeightCommonSource prob`, source `ShiftSource.ofProblem prob`). -/
theorem int_hb_integer_gap_fixedWeight (prob : FixedWeightProblem) (D : ShellHBData)
    (F : HBSiteFamily D) :
    ∃ C₁ : ℝ, ∀ᶠ c : ℝ in atTop,
      IsGreatest (constrainedIntGapsS (ShiftSource.ofProblem prob) c (hbSiteSet D (F.s c)))
        (constrainedIntThresholdS (ShiftSource.ofProblem prob) c (hbSiteSet D (F.s c))) ∧
      0 ≤ constrainedThresholdS (ShiftSource.ofProblem prob) c (hbSiteSet D (F.s c)) -
          constrainedIntThresholdS (ShiftSource.ofProblem prob) c (hbSiteSet D (F.s c)) ∧
      constrainedThresholdS (ShiftSource.ofProblem prob) c (hbSiteSet D (F.s c)) -
          constrainedIntThresholdS (ShiftSource.ofProblem prob) c (hbSiteSet D (F.s c)) ≤
        Real.exp (-intL * c + C₁ * c ^ ((2 : ℝ) / 3)) :=
  int_hb_integer_gap (fixedWeightCommonSource prob) D F

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_integer_gap_fixedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_integer_gap_fixedWeight

/-- **Theorem INT-3HB (`int:hb-integer`), attainment and positive site masses.**  For large `c`:
(1) the integer optimum is attained, by an integer counting crossing measure carried by
`{prescribed sites} ∪ [B^ℤ, ∞)` (`int:obstr`(a), `int_obstr_a_src`);
(2) every crossing measure carried by `{prescribed sites} ∪ [B^ℤ, ∞)`, in particular every integer
optimiser, has mass at least `1` at each prescribed site (spectral rigidity, `hb_site_mass_ge_one`, using
`0 ≤ B - B^ℤ ≤ 1`). -/
theorem int_hb_integer_optimiser (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) :
    ∀ᶠ c : ℝ in atTop,
      (∃ meas : SourceCrossingMeasure C.src (c / 12),
        meas.ν (hbSiteSet D (F.s c) ∪ Ici (hbIntThreshold C D F c))ᶜ = 0 ∧ IsIntegerCounting meas.ν) ∧
      ∀ meas : SourceCrossingMeasure C.src (c / 12),
        meas.ν (hbSiteSet D (F.s c) ∪ Ici (hbIntThreshold C D F c))ᶜ = 0 →
          ∀ z ∈ D.S, z ≠ D.tm → 1 ≤ meas.ν.real {F.s c z} := by
  obtain ⟨C₁, h⟩ := hb_integer_gap_core C D F
  filter_upwards [h, hb_site_mass_ge_one C D F] with c hc hmass
  obtain ⟨hgreat, -, hle, hge, hη1⟩ := hc
  refine ⟨by obtain ⟨meas, hs, hi⟩ := hgreat.1.2; exact ⟨meas, hs, hi⟩, ?_⟩
  intro meas hsupp z hz hzt
  have h0 : 0 ≤ F.B C c - hbIntThreshold C D F c := by linarith
  have h1 : F.B C c - hbIntThreshold C D F c ≤ 1 := by linarith
  refine hmass _ h0 h1 meas ?_ z hz hzt
  have : F.B C c - (F.B C c - hbIntThreshold C D F c) = hbIntThreshold C D F c := by ring
  rw [this]; exact hsupp

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_integer_optimiser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_integer_optimiser

end FormalResearch.ModularBootstrap.Integrality
