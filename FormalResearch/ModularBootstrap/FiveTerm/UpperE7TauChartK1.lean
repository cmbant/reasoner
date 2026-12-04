module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartK2

/-!
# FIVE-U package E7, part 100 (K1): smooth cutoff of the chart kernel

`chartKer` is only known to be `C^2` on an open set `U × U` (K2). `pieceL_hasDerivAt` wants a kernel that is
`C^2` on all of `(0, ∞)²`. Multiplying by a product of smooth cutoffs fixes this:

* `χ` is `C^∞` on `ℝ`, `χ = 1` on the closed interval `I = [m - r, m + r]`, and `χ = 0` outside the
  compact interval `I' = [m - R, m + R]` (`0 < r < R`);
* `I' ⊆ U`, so `G(x, y) = χ x · χ y · chartKer P c x y` is `C^2` on the open set `U × U`, and it vanishes on the
  open sets `{x ∉ I'}` and `{y ∉ I'}`; these three open sets cover `ℝ²`, so `G` is `C^2` on `ℝ²`;
* `G = chartKer` on `I × I`.

Parameters: the centre `m`, the radii `r < R` (the E7 agent chooses them; `I` is where the kernel is used, `I'` is
inside `U`). `exists_chartCutoff` gives `χ` from a `ContDiffBump`. Hypotheses: `U` open, `I' ⊆ U`, and K2's
conclusion (`hker`, `ContDiffOn ℝ 2` on `U × U`); `cutoff_chartKer_contDiff_of_window` discharges `hker`
from K2's hypotheses. Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.Upper.Ramped

/-- A smooth cutoff: `C^∞`, `1` on `[m - r, m + r]`, `0` outside `[m - R, m + R]`, for `0 < r < R`. -/
theorem exists_chartCutoff (m r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t ∈ Icc (m - r) (m + r), χ t = 1) ∧
      (∀ t, t ∉ Icc (m - R) (m + R) → χ t = 0) := by
  let f : ContDiffBump m := { rIn := r, rOut := R, rIn_pos := hr, rIn_lt_rOut := hrR }
  have hin : ∀ t ∈ Icc (m - r) (m + r), t ∈ Metric.closedBall m r := fun t ht => by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  have hout : ∀ t, t ∉ Icc (m - R) (m + R) → R ≤ dist t m := fun t ht => by
    by_contra h
    rw [not_le, Real.dist_eq] at h
    exact ht ⟨by linarith [(abs_lt.1 h).1], by linarith [(abs_lt.1 h).2]⟩
  exact ⟨f, f.contDiff, fun t ht => f.one_of_mem_closedBall (hin t ht),
    fun t ht => f.zero_of_le_dist (hout t ht)⟩

/-- **K1: the cutoff chart kernel is `C^2` on `ℝ²`.** Let `χ` be smooth with `χ = 1` on `I = [m - r, m + r]` and
`χ = 0` off `I' = [m - R, m + R]`, `I' ⊆ U` with `U` open, and let `chartKer` be `C^2` on `U × U` (K2).
Then `(x, y) ↦ χ x · χ y · chartKer P c x y` is `C^2` on all of `ℝ²` (only `χ = 0` off `I'` is used there; `χ = 1` on `I`
gives the agreement `cutoff_chartKer_eq` on `I × I`). -/
theorem cutoff_chartKer_contDiff (P : CutoffParams) (c : ℝ) {U : Set ℝ} (hU : IsOpen U) (m R : ℝ)
    (hIR : Icc (m - R) (m + R) ⊆ U) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχ0 : ∀ t, t ∉ Icc (m - R) (m + R) → χ t = 0)
    (hker : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => chartKer P c p.1 p.2) (U ×ˢ U)) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ => χ p.1 * χ p.2 * chartKer P c p.1 p.2) := by
  have hA : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => χ p.1) (univ) :=
    ((hχ.comp contDiff_fst).of_le (by norm_num)).contDiffOn
  have hB : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => χ p.2) (univ) :=
    ((hχ.comp contDiff_snd).of_le (by norm_num)).contDiffOn
  -- on `U × U`: product of smooth factors and `chartKer`
  have hGU : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => χ p.1 * χ p.2 * chartKer P c p.1 p.2) (U ×ˢ U) :=
    (hA.mono (subset_univ _)).mul (hB.mono (subset_univ _)) |>.mul hker
  -- on `{x ∉ I'}` and `{y ∉ I'}` the function vanishes
  have hGu : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => χ p.1 * χ p.2 * chartKer P c p.1 p.2)
      {p : ℝ × ℝ | p.1 ∉ Icc (m - R) (m + R)} :=
    (contDiffOn_const (c := (0 : ℝ))).congr fun p hp => by
      simp only [hχ0 p.1 hp, zero_mul]
  have hGv : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => χ p.1 * χ p.2 * chartKer P c p.1 p.2)
      {p : ℝ × ℝ | p.2 ∉ Icc (m - R) (m + R)} :=
    (contDiffOn_const (c := (0 : ℝ))).congr fun p hp => by
      simp only [hχ0 p.2 hp, mul_zero, zero_mul]
  have hUopen : IsOpen (U ×ˢ U) := hU.prod hU
  have hu : IsOpen {p : ℝ × ℝ | p.1 ∉ Icc (m - R) (m + R)} :=
    isClosed_Icc.isOpen_compl.preimage continuous_fst
  have hv : IsOpen {p : ℝ × ℝ | p.2 ∉ Icc (m - R) (m + R)} :=
    isClosed_Icc.isOpen_compl.preimage continuous_snd
  rw [contDiff_iff_contDiffAt]
  rintro ⟨a, b⟩
  by_cases ha : a ∈ Icc (m - R) (m + R)
  · by_cases hb : b ∈ Icc (m - R) (m + R)
    · exact hGU.contDiffAt (hUopen.mem_nhds ⟨hIR ha, hIR hb⟩)
    · exact hGv.contDiffAt (hv.mem_nhds hb)
  · exact hGu.contDiffAt (hu.mem_nhds ha)

/-- The cutoff kernel agrees with `chartKer` on `I × I`. -/
theorem cutoff_chartKer_eq (P : CutoffParams) (c : ℝ) (m r : ℝ) (χ : ℝ → ℝ)
    (hχ1 : ∀ t ∈ Icc (m - r) (m + r), χ t = 1) :
    ∀ p ∈ Icc (m - r) (m + r) ×ˢ Icc (m - r) (m + r),
      χ p.1 * χ p.2 * chartKer P c p.1 p.2 = chartKer P c p.1 p.2 :=
  fun p hp => by simp only [hχ1 p.1 hp.1, hχ1 p.2 hp.2, mul_one, one_mul]

/-- **K1 from K2's hypotheses**: the same conclusion, with `hker` discharged by `chartKer_contDiffOn_two`. -/
theorem cutoff_chartKer_contDiff_of_window (P : CutoffParams) (c : ℝ) {U : Set ℝ} (hU : IsOpen U)
    (hconv : Convex ℝ U) (hUpos : U ⊆ Ioi 0) (τ0 : ℝ)
    (hψ : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ContDiffOn ℝ ⊤ (psiDelta δ) (Ioo (-τ0) τ0))
    (hτU : ∀ x ∈ U, langerTau x ∈ Ioo (-τ0) τ0)
    (hδ : 0 < delta P c ∧ delta P c < 1 / 4)
    (hpos : ∀ x ∈ U, ∀ y ∈ U, 0 < dslope langerTau y x ∧ 0 < dslope (tauHat P c) y x)
    (m R : ℝ) (hIR : Icc (m - R) (m + R) ⊆ U) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχ0 : ∀ t, t ∉ Icc (m - R) (m + R) → χ t = 0) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ => χ p.1 * χ p.2 * chartKer P c p.1 p.2) :=
  cutoff_chartKer_contDiff P c hU m R hIR χ hχ hχ0
    (chartKer_contDiffOn_two P c hU hconv hUpos τ0 hψ hτU hδ hpos)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.exists_chartCutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_chartCutoff

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.cutoff_chartKer_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cutoff_chartKer_contDiff

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.cutoff_chartKer_contDiff_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cutoff_chartKer_contDiff_of_window

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **K1: the cutoff chart kernel is `C^2` on `ℝ²`.** Let `χ` be smooth with `χ = 1` on `I = [m - r, m + r]` and
`χ = 0` off `I' = [m - R, m + R]`, `I' ⊆ U` with `U` open, and let `chartKer` be `C^2` on `U × U` (K2).
Then `(x, y) ↦ χ x · χ y · chartKer P c x y` is `C^2` on all of `ℝ²` (only `χ = 0` off `I'` is used there; `χ = 1` on `I`
gives the agreement `cutoff_chartKer_eq` on `I × I`). -/
theorem cutoff_chartKer_contDiffOf (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) {U : Set ℝ} (hU : IsOpen U) (m R : ℝ)
    (hIR : Icc (m - R) (m + R) ⊆ U) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχ0 : ∀ t, t ∉ Icc (m - R) (m + R) → χ t = 0)
    (hker : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => chartKerOf D P c p.1 p.2) (U ×ˢ U)) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ => χ p.1 * χ p.2 * chartKerOf D P c p.1 p.2) := by
  have hA : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => χ p.1) (univ) :=
    ((hχ.comp contDiff_fst).of_le (by norm_num)).contDiffOn
  have hB : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => χ p.2) (univ) :=
    ((hχ.comp contDiff_snd).of_le (by norm_num)).contDiffOn
  -- on `U × U`: product of smooth factors and `chartKer`
  have hGU : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => χ p.1 * χ p.2 * chartKerOf D P c p.1 p.2) (U ×ˢ U) :=
    (hA.mono (subset_univ _)).mul (hB.mono (subset_univ _)) |>.mul hker
  -- on `{x ∉ I'}` and `{y ∉ I'}` the function vanishes
  have hGu : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => χ p.1 * χ p.2 * chartKerOf D P c p.1 p.2)
      {p : ℝ × ℝ | p.1 ∉ Icc (m - R) (m + R)} :=
    (contDiffOn_const (c := (0 : ℝ))).congr fun p hp => by
      simp only [hχ0 p.1 hp, zero_mul]
  have hGv : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => χ p.1 * χ p.2 * chartKerOf D P c p.1 p.2)
      {p : ℝ × ℝ | p.2 ∉ Icc (m - R) (m + R)} :=
    (contDiffOn_const (c := (0 : ℝ))).congr fun p hp => by
      simp only [hχ0 p.2 hp, mul_zero, zero_mul]
  have hUopen : IsOpen (U ×ˢ U) := hU.prod hU
  have hu : IsOpen {p : ℝ × ℝ | p.1 ∉ Icc (m - R) (m + R)} :=
    isClosed_Icc.isOpen_compl.preimage continuous_fst
  have hv : IsOpen {p : ℝ × ℝ | p.2 ∉ Icc (m - R) (m + R)} :=
    isClosed_Icc.isOpen_compl.preimage continuous_snd
  rw [contDiff_iff_contDiffAt]
  rintro ⟨a, b⟩
  by_cases ha : a ∈ Icc (m - R) (m + R)
  · by_cases hb : b ∈ Icc (m - R) (m + R)
    · exact hGU.contDiffAt (hUopen.mem_nhds ⟨hIR ha, hIR hb⟩)
    · exact hGv.contDiffAt (hv.mem_nhds hb)
  · exact hGu.contDiffAt (hu.mem_nhds ha)


/-- The cutoff kernel agrees with `chartKer` on `I × I`. -/
theorem cutoff_chartKer_eqOf (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) (m r : ℝ) (χ : ℝ → ℝ)
    (hχ1 : ∀ t ∈ Icc (m - r) (m + r), χ t = 1) :
    ∀ p ∈ Icc (m - r) (m + r) ×ˢ Icc (m - r) (m + r),
      χ p.1 * χ p.2 * chartKerOf D P c p.1 p.2 = chartKerOf D P c p.1 p.2 :=
  fun p hp => by simp only [hχ1 p.1 hp.1, hχ1 p.2 hp.2, mul_one, one_mul]


/-- **K1 from K2's hypotheses**: the same conclusion, with `hker` discharged by `chartKer_contDiffOn_two`. -/
theorem cutoff_chartKer_contDiff_of_windowOf (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) {U : Set ℝ} (hU : IsOpen U)
    (hconv : Convex ℝ U) (hUpos : U ⊆ Ioi 0) (τ0 : ℝ)
    (hψ : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ContDiffOn ℝ ⊤ (UpperE0.psiDeltaOf D δ) (Ioo (-τ0) τ0))
    (hτU : ∀ x ∈ U, langerTau x ∈ Ioo (-τ0) τ0)
    (hδ : 0 < delta P c ∧ delta P c < 1 / 4)
    (hpos : ∀ x ∈ U, ∀ y ∈ U, 0 < dslope langerTau y x ∧ 0 < dslope (tauHatOf D P c) y x)
    (m R : ℝ) (hIR : Icc (m - R) (m + R) ⊆ U) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχ0 : ∀ t, t ∉ Icc (m - R) (m + R) → χ t = 0) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ => χ p.1 * χ p.2 * chartKerOf D P c p.1 p.2) :=
  cutoff_chartKer_contDiffOf D P c hU m R hIR χ hχ hχ0
    (chartKer_contDiffOn_twoOf D P c hU hconv hUpos τ0 hψ hτU hδ hpos)


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.cutoff_chartKer_contDiffOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cutoff_chartKer_contDiffOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.cutoff_chartKer_eqOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cutoff_chartKer_eqOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.cutoff_chartKer_contDiff_of_windowOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cutoff_chartKer_contDiff_of_windowOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
