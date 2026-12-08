module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.TheoremB.ComparisonMatrix
public import FormalResearch.JacobiEigenvectors.TheoremB.StdDM
public import FormalResearch.JacobiEigenvectors.TheoremA.StepZero

/-!
# Paper J, Theorem B, Track B: column margin and disjoint block partition (structural gap (ii))

Source: Paper J `Weyl/jacobi_eigenvectors/paper/parts/thmB.tex`, Section `sec:thb-proof` (*Bulk seam*,
*Soft seam*, and closing paragraph).  Structural gap: `ChartInputs` gives the blocks no margin; `HasMargin` (`ComparisonMatrix.lean`) supplies it without changing `ChartInputs`.

In `thb_seams_bulk_of_charts` and `thb_seams_soft_of_charts` / `thb_seams_softLo_of_charts`, the
far-eigenvalue separation hypothesis `hfar` requires every column `k` of a block to lie at a fixed
positive margin `cs > 0` inside the interval where the near bounds hold (`[lo ν, hi ν]` for bulk
block `ν`, `|X - bandHi p| ≤ softUpL.δ0` for the upper soft block, `|X - bandLo p| ≤ softLoL.δ0`
for the lower soft block).

## Construction (no change to `ChartInputs` needed)

From the existing `ChartInputs` fields `cover_bulk` (relative interior) and `cover` (strict overlap
of the soft windows with `[Jlo, Jhi]`), together with compactness of `K` and `StdDM F K Kidx`:

1. `exists_bulk_delta`: for any `ε > 0`, the shrunken interval `[Jlo + ε, Jhi - ε]` is covered by
   the **open** intervals `(lo ν, hi ν)`, so by compactness there is `δ ∈ (0, ε]` such that every
   `X ∈ [Jlo + ε, Jhi - ε]` lies in `[lo ν + δ, hi ν - δ]` for some `ν`.
2. `exists_hasMargin`: continuity of `bandHi` and `bandLo` on the compact frozen parameter set
   `paramSet K t1` (`CoreReg.contBandHi` and `CoreReg.neg.contBandHi`) gives `ε > 0` with
   `bandHi p + 2 ε ≤ Jhi + softUpL.δ0` and `Jlo - softLoL.δ0 + 2 ε ≤ bandLo p` on `paramSet K t1`,
   and step 1 gives `δ ∈ (0, ε]`.
3. Defining `marginPair CI = (ε, δ)` via `Classical.choose` on `∃ ε δ, HasMargin CI ε δ` (and
   `(0, 0)` otherwise), the margin-aware block assignment `blockOfM CI X` assigns:
   - bulk block `ν` (least index) when `∃ ν, lo ν + δ ≤ X ≤ hi ν - δ`;
   - upper soft block when no shrunken bulk block contains `X` and `Jhi - ε < X`;
   - lower soft block otherwise (which forces `X < Jlo + ε`).
4. This partitions `Fin (N + 1)` into `CI.nb + 2` pairwise disjoint blocks, with near membership
   and `hfar` separation `cs = δ` (bulk) and `cs = ε` (soft upper/lower), even in the degenerate
   case `Jlo = Jhi`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremB

open Finset Set FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Charts
  FormalResearch.JacobiEigenvectors.TheoremA
open scoped Classical

variable {Par : Type*} [TopologicalSpace Par]

/-! ### Block column sets -/

section MarginDef

variable {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} {t0 : ℝ} {m q : ℕ}
  {U V : ℝ → ℝ → ℝ} {cPC CPC : ℝ}

/-- Bulk block `ν` column set. -/
def bulkBlockM (CI : ChartInputs F K Kidx t0 m q U V cPC CPC) {N : ℕ}
    (Xs : Fin (N + 1) → ℝ) (ν : Fin CI.nb) : Finset (Fin (N + 1)) :=
  Finset.univ.filter fun k => blockOf CI (Xs k) = some ν

/-- Upper soft block column set. -/
def softUpBlockM (CI : ChartInputs F K Kidx t0 m q U V cPC CPC) {N : ℕ}
    (Xs : Fin (N + 1) → ℝ) : Finset (Fin (N + 1)) :=
  Finset.univ.filter fun k => blockOf CI (Xs k) = none ∧ CI.Jhi - marginEps CI < Xs k

/-- Lower soft block column set. -/
def softLoBlockM (CI : ChartInputs F K Kidx t0 m q U V cPC CPC) {N : ℕ}
    (Xs : Fin (N + 1) → ℝ) : Finset (Fin (N + 1)) :=
  Finset.univ.filter fun k => blockOf CI (Xs k) = none ∧ ¬(CI.Jhi - marginEps CI < Xs k)

end MarginDef

/-! ### Existence of margins from `ChartInputs.cover_bulk`, `cover`, and `StdDM` -/

section MarginExist

variable {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} {t0 : ℝ} {m q : ℕ}
  {U V : ℝ → ℝ → ℝ} {cPC CPC : ℝ}

/-- Lebesgue-number lemma for the relative-interior bulk cover on `[Jlo + ε, Jhi - ε]`. -/
lemma exists_bulk_delta (CI : ChartInputs F K Kidx t0 m q U V cPC CPC) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ X, CI.Jlo + ε ≤ X → X ≤ CI.Jhi - ε →
      ∃ ν : Fin CI.nb, CI.lo ν + δ ≤ X ∧ X ≤ CI.hi ν - δ := by
  by_cases hempty : CI.Jhi - ε < CI.Jlo + ε
  · exact ⟨ε, hε, le_rfl, fun X h1 h2 => absurd (h1.trans h2) (not_le.mpr hempty)⟩
  · push Not at hempty
    have hX0 : CI.Jlo + ε ∈ Set.Icc (CI.Jlo + ε) (CI.Jhi - ε) := ⟨le_rfl, hempty⟩
    obtain ⟨ν0, -⟩ := CI.cover_bulk (CI.Jlo + ε) (by linarith) (by linarith)
    have hne : (Finset.univ : Finset (Fin CI.nb)).Nonempty := ⟨ν0, Finset.mem_univ _⟩
    let g : ℝ → ℝ := fun X => Finset.univ.sup' hne fun ν : Fin CI.nb => min (X - CI.lo ν) (CI.hi ν - X)
    have hg_cont : Continuous g := by
      have hsup : ∀ s : Finset (Fin CI.nb), (hs : s.Nonempty) →
          Continuous (fun X : ℝ => s.sup' hs fun ν : Fin CI.nb => min (X - CI.lo ν) (CI.hi ν - X)) := by
        intro s hs
        induction hs using Finset.Nonempty.cons_induction with
        | singleton ν =>
          simp only [Finset.sup'_singleton]
          exact (continuous_id.sub continuous_const).min (continuous_const.sub continuous_id)
        | cons ν t hν ht ih =>
          simp only [Finset.sup'_cons ht]
          exact ((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id)).max ih
      exact hsup Finset.univ hne
    obtain ⟨Xm, hXm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨CI.Jlo + ε, hX0⟩ hg_cont.continuousOn
    have hg_pos : 0 < g Xm := by
      obtain ⟨ν, hlo, hhi, hlo', hhi'⟩ := CI.cover_bulk Xm (by linarith [hXm.1]) (by linarith [hXm.2])
      have h1 : CI.lo ν < Xm := by
        rcases hlo' with h | h
        · exact h
        · linarith [hXm.1]
      have h2 : Xm < CI.hi ν := by
        rcases hhi' with h | h
        · exact h
        · linarith [hXm.2]
      have hmin_pos : 0 < min (Xm - CI.lo ν) (CI.hi ν - Xm) := lt_min (by linarith) (by linarith)
      exact lt_of_lt_of_le hmin_pos (Finset.le_sup' (fun ν : Fin CI.nb => min (Xm - CI.lo ν) (CI.hi ν - Xm)) (Finset.mem_univ ν))
    refine ⟨min ε (g Xm), lt_min hε hg_pos, min_le_left _ _, fun X h1 h2 => ?_⟩
    have hle : g Xm ≤ g X := hmin ⟨h1, h2⟩
    obtain ⟨ν, _, hν⟩ := Finset.exists_mem_eq_sup' hne (fun ν : Fin CI.nb => min (X - CI.lo ν) (CI.hi ν - X))
    have hmin_ge : min ε (g Xm) ≤ min (X - CI.lo ν) (CI.hi ν - X) := by
      calc min ε (g Xm) ≤ g Xm := min_le_right _ _
        _ ≤ g X := hle
        _ = min (X - CI.lo ν) (CI.hi ν - X) := hν
    exact ⟨ν, by linarith [le_min_iff.mp hmin_ge |>.1], by linarith [le_min_iff.mp hmin_ge |>.2]⟩

/-- Existence of positive margins `(ε, δ)` from `IsCompact K`, `HypOn F K`, `StdDM F K Kidx`, and `0 < t0`. -/
theorem exists_hasMargin (CI : ChartInputs F K Kidx t0 m q U V cPC CPC)
    (hK : IsCompact K) (hH : HypOn F K) (hD : StdDM F K Kidx) (ht0 : 0 < t0) :
    ∃ ε δ : ℝ, HasMargin CI ε δ := by
  rcases K.eq_empty_or_nonempty with hKe | ⟨μ0, hμ0⟩
  · obtain ⟨δ, hδ0, hδ1, hbulk⟩ := exists_bulk_delta CI one_pos
    refine ⟨1, δ, hδ0, hδ1, hbulk, t0, ht0, le_rfl, fun p hp => ?_⟩
    simp [paramSet, hKe] at hp
  · obtain ⟨r0, hfr⟩ := hD.frozen
    obtain ⟨t2, ht2, hstd2⟩ := HypMorse.frozenStandard_of_reg F K Kidx r0 hK hH hfr
    set t1 := min t0 t2
    have ht1 : 0 < t1 := lt_min ht0 ht2
    have hsub : paramSet K t1 ⊆ paramSet K t2 := fun p hp =>
      ⟨hp.1, Set.Icc_subset_Icc (by linarith [min_le_right t0 t2]) (min_le_right t0 t2) hp.2⟩
    have hsub0 : paramSet K t1 ⊆ paramSet K t0 := fun p hp =>
      ⟨hp.1, Set.Icc_subset_Icc (by linarith [min_le_left t0 t2]) (min_le_left t0 t2) hp.2⟩
    have hP1 : IsCompact (paramSet K t1) := hK.prod isCompact_Icc
    have hP1_ne : (paramSet K t1).Nonempty := ⟨(μ0, 0), hμ0, by linarith, by linarith⟩
    have hcr2 : CoreReg (frozenFamily F Kidx) (paramSet K t2) 2 := coreReg_of_EK hstd2.1 hstd2.2.1
    have hcontHi2 : ContinuousOn (frozenFamily F Kidx).bandHi (paramSet K t2) :=
      continuousOn_iff_continuous_domRestrict.mpr hcr2.contBandHi
    have hcontLo2 : ContinuousOn (frozenFamily F Kidx).bandLo (paramSet K t2) := by
      have hneg : ContinuousOn (negFamily (frozenFamily F Kidx)).bandHi (paramSet K t2) :=
        continuousOn_iff_continuous_domRestrict.mpr hcr2.neg.contBandHi
      have heq : (frozenFamily F Kidx).bandLo = fun p => -((negFamily (frozenFamily F Kidx)).bandHi p) := by
        funext p; rw [negFamily_bandHi, neg_neg]
      rw [heq]; exact hneg.neg
    let φ : Par × ℝ → ℝ := fun p =>
      min (CI.Jhi + CI.softUpL.δ0 - (frozenFamily F Kidx).bandHi p)
          ((frozenFamily F Kidx).bandLo p - (CI.Jlo - CI.softLoL.δ0))
    have hφ_cont : ContinuousOn φ (paramSet K t1) := fun x hx =>
      ((continuousOn_const.sub (hcontHi2.mono hsub)) x hx).min
        (((hcontLo2.mono hsub).sub continuousOn_const) x hx)
    obtain ⟨pm, hpm, hmin⟩ := hP1.exists_isMinOn hP1_ne hφ_cont
    have hφ_pos : 0 < φ pm := by
      have hcov := CI.cover pm (hsub0 hpm)
      exact lt_min (by linarith [hcov.2.2.2.1]) (by linarith [hcov.2.2.2.2])
    set ε := φ pm / 2
    have hε : 0 < ε := half_pos hφ_pos
    obtain ⟨δ, hδ0, hδ1, hbulk⟩ := exists_bulk_delta CI hε
    refine ⟨ε, δ, hδ0, hδ1, hbulk, t1, ht1, min_le_left t0 t2, fun p hp => ?_⟩
    have hle : φ pm ≤ φ p := hmin hp
    have h1 : 2 * ε ≤ CI.Jhi + CI.softUpL.δ0 - (frozenFamily F Kidx).bandHi p := by
      have := hle.trans (min_le_left _ _); dsimp [ε]; linarith
    have h2 : 2 * ε ≤ (frozenFamily F Kidx).bandLo p - (CI.Jlo - CI.softLoL.δ0) := by
      have := hle.trans (min_le_right _ _); dsimp [ε]; linarith
    exact ⟨by linarith, by linarith⟩

end MarginExist

/-! ### Block partition, near bounds, and `hfar` separation -/

section BlocksAndFar

variable {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} {t0 : ℝ} {m q : ℕ}
  {U V : ℝ → ℝ → ℝ} {cPC CPC : ℝ}

/-- Every column `k : Fin (N + 1)` belongs to a unique block among `bulkBlockM ν`, `softUpBlockM`, `softLoBlockM`. -/
lemma block_partition_cases (CI : ChartInputs F K Kidx t0 m q U V cPC CPC) {N : ℕ}
    (Xs : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    (∃ ν : Fin CI.nb, k ∈ bulkBlockM CI Xs ν) ∨ k ∈ softUpBlockM CI Xs ∨ k ∈ softLoBlockM CI Xs := by
  cases h : blockOf CI (Xs k) with
  | some ν => exact Or.inl ⟨ν, Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩⟩
  | none =>
    by_cases hup : CI.Jhi - marginEps CI < Xs k
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h, hup⟩))
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h, hup⟩))

lemma bulkBlockM_disjoint (CI : ChartInputs F K Kidx t0 m q U V cPC CPC) {N : ℕ}
    (Xs : Fin (N + 1) → ℝ) {ν₁ ν₂ : Fin CI.nb} (hne : ν₁ ≠ ν₂) :
    Disjoint (bulkBlockM CI Xs ν₁) (bulkBlockM CI Xs ν₂) := by
  rw [Finset.disjoint_left]
  intro k h1 h2
  rw [bulkBlockM, Finset.mem_filter] at h1 h2
  exact hne (Option.some.inj (h1.2.symm.trans h2.2))

lemma bulkBlockM_disjoint_softUp (CI : ChartInputs F K Kidx t0 m q U V cPC CPC) {N : ℕ}
    (Xs : Fin (N + 1) → ℝ) (ν : Fin CI.nb) :
    Disjoint (bulkBlockM CI Xs ν) (softUpBlockM CI Xs) := by
  rw [Finset.disjoint_left]
  intro k h1 h2
  rw [bulkBlockM, Finset.mem_filter] at h1
  rw [softUpBlockM, Finset.mem_filter] at h2
  exact Option.some_ne_none ν (h1.2.symm.trans h2.2.1)

lemma bulkBlockM_disjoint_softLo (CI : ChartInputs F K Kidx t0 m q U V cPC CPC) {N : ℕ}
    (Xs : Fin (N + 1) → ℝ) (ν : Fin CI.nb) :
    Disjoint (bulkBlockM CI Xs ν) (softLoBlockM CI Xs) := by
  rw [Finset.disjoint_left]
  intro k h1 h2
  rw [bulkBlockM, Finset.mem_filter] at h1
  rw [softLoBlockM, Finset.mem_filter] at h2
  exact Option.some_ne_none ν (h1.2.symm.trans h2.2.1)

lemma softUpBlockM_disjoint_softLo (CI : ChartInputs F K Kidx t0 m q U V cPC CPC) {N : ℕ}
    (Xs : Fin (N + 1) → ℝ) :
    Disjoint (softUpBlockM CI Xs) (softLoBlockM CI Xs) := by
  rw [Finset.disjoint_left]
  intro k h1 h2
  rw [softUpBlockM, Finset.mem_filter] at h1
  rw [softLoBlockM, Finset.mem_filter] at h2
  exact h2.2.2 h1.2.2

/-- Bulk block near membership and `hfar` separation (`cs = marginDel CI`). -/
lemma bulkBlockM_near_and_far (CI : ChartInputs F K Kidx t0 m q U V cPC CPC)
    (hm : HasMargin CI (marginEps CI) (marginDel CI)) {N : ℕ} (Xs : Fin (N + 1) → ℝ) (ν : Fin CI.nb)
    {k : Fin (N + 1)} (hk : k ∈ bulkBlockM CI Xs ν) :
    (CI.lo ν ≤ Xs k ∧ Xs k ≤ CI.hi ν) ∧
    (∀ j : Fin (N + 1), ¬(CI.lo ν ≤ Xs j ∧ Xs j ≤ CI.hi ν) → marginDel CI ≤ |Xs j - Xs k|) := by
  rw [bulkBlockM, Finset.mem_filter] at hk
  have hmem := hk.2
  unfold blockOf at hmem
  split_ifs at hmem with hex
  have hν : blockIdx CI (Xs k) hex = ν := Option.some.inj hmem
  have hsp := blockIdx_spec CI (Xs k) hex
  rw [hν] at hsp
  refine ⟨⟨by linarith [hm.1, hsp.1], by linarith [hm.1, hsp.2]⟩, fun j hj => ?_⟩
  rcases not_and_or.mp hj with h1 | h2
  · rw [abs_of_nonpos (by linarith [h1, hsp.1, hm.1])]; linarith [h1, hsp.1]
  · rw [abs_of_nonneg (by linarith [h2, hsp.2, hm.1])]; linarith [h2, hsp.2]

/-- Upper soft block near membership and `hfar` separation (`cs = marginEps CI`). -/
lemma softUpBlockM_near_and_far (CI : ChartInputs F K Kidx t0 m q U V cPC CPC)
    (hm : HasMargin CI (marginEps CI) (marginDel CI))
    {p : Par × ℝ} (hp : (frozenFamily F Kidx).bandHi p + 2 * marginEps CI ≤ CI.Jhi + CI.softUpL.δ0)
    {N : ℕ} (Xs : Fin (N + 1) → ℝ)
    (hspec : ∀ j : Fin (N + 1), Xs j ≤ (frozenFamily F Kidx).bandHi p + CI.softUpL.δ0)
    {k : Fin (N + 1)} (hk : k ∈ softUpBlockM CI Xs) :
    |Xs k - (frozenFamily F Kidx).bandHi p| ≤ CI.softUpL.δ0 ∧
    (∀ j : Fin (N + 1), ¬(|Xs j - (frozenFamily F Kidx).bandHi p| ≤ CI.softUpL.δ0) →
      marginEps CI ≤ |Xs j - Xs k|) := by
  rw [softUpBlockM, Finset.mem_filter] at hk
  have hgt : CI.Jhi - marginEps CI < Xs k := hk.2.2
  have hε : 0 < marginEps CI := lt_of_lt_of_le hm.1 hm.2.1
  have hk_up := hspec k
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, fun j hj => ?_⟩
  have hj_up := hspec j
  have hj_lo : Xs j < (frozenFamily F Kidx).bandHi p - CI.softUpL.δ0 := by
    by_contra hcon
    push Not at hcon
    exact hj (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [abs_of_nonpos (by linarith)]; linarith

/-- Lower soft block near membership and `hfar` separation (`cs = marginEps CI`). -/
lemma softLoBlockM_near_and_far (CI : ChartInputs F K Kidx t0 m q U V cPC CPC)
    (hm : HasMargin CI (marginEps CI) (marginDel CI))
    {p : Par × ℝ} (hp : CI.Jlo - CI.softLoL.δ0 + 2 * marginEps CI ≤ (frozenFamily F Kidx).bandLo p)
    {N : ℕ} (Xs : Fin (N + 1) → ℝ)
    (hspec : ∀ j : Fin (N + 1), (frozenFamily F Kidx).bandLo p - CI.softLoL.δ0 ≤ Xs j)
    {k : Fin (N + 1)} (hk : k ∈ softLoBlockM CI Xs) :
    |Xs k - (frozenFamily F Kidx).bandLo p| ≤ CI.softLoL.δ0 ∧
    (∀ j : Fin (N + 1), ¬(|Xs j - (frozenFamily F Kidx).bandLo p| ≤ CI.softLoL.δ0) →
      marginEps CI ≤ |Xs j - Xs k|) := by
  rw [softLoBlockM, Finset.mem_filter] at hk
  have hnone := hk.2.1
  have hle : Xs k ≤ CI.Jhi - marginEps CI := not_lt.mp hk.2.2
  have hε : 0 < marginEps CI := lt_of_lt_of_le hm.1 hm.2.1
  have hlt : Xs k < CI.Jlo + marginEps CI := by
    by_contra hcon
    push Not at hcon
    have hex := hm.2.2.1 (Xs k) hcon hle
    unfold blockOf at hnone
    simp only [hex, dite_true] at hnone
    exact Option.some_ne_none _ hnone
  have hk_lo := hspec k
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, fun j hj => ?_⟩
  have hj_lo := hspec j
  have hj_hi : (frozenFamily F Kidx).bandLo p + CI.softLoL.δ0 < Xs j := by
    by_contra hcon
    push Not at hcon
    exact hj (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [abs_of_nonneg (by linarith)]; linarith

/-- On `bulkBlockM CI Xs ν`, `compColumn` equals `bulkColAt` for block `ν`. -/
lemma compColumn_bulk (CI : ChartInputs F K Kidx t0 m q U V cPC CPC) (spl : Fin CI.nb → ℝ)
    (μ : Par) (N : ℕ) (Xs : Fin (N + 1) → ℝ) (ν : Fin CI.nb) {k : Fin (N + 1)}
    (hk : k ∈ bulkBlockM CI Xs ν) (n : ℤ) :
    compColumn CI spl μ N (Xs k) n =
      bulkColAt (CI.bulkL ν) (CI.bulkR ν) (atStep F μ N) (Xs k) N
        (nearestRow (F.step N) (spl ν)) n := by
  rw [bulkBlockM, Finset.mem_filter] at hk
  have hmem := hk.2
  unfold compColumn
  unfold blockOf at hmem
  split_ifs at hmem with hex
  have hν : blockIdx CI (Xs k) hex = ν := Option.some.inj hmem
  simp only [hex, dite_true]
  subst hν; rfl

/-- On `softUpBlockM CI Xs`, `compColumn` equals `softColAt` for the upper edge. -/
lemma compColumn_softUp (CI : ChartInputs F K Kidx t0 m q U V cPC CPC) (spl : Fin CI.nb → ℝ)
    (μ : Par) (N : ℕ) (Xs : Fin (N + 1) → ℝ) {k : Fin (N + 1)}
    (hk : k ∈ softUpBlockM CI Xs) (n : ℤ) :
    compColumn CI spl μ N (Xs k) n =
      softColAt CI.softUpL CI.softUpR (atStep F μ N) (Xs k) N
        (nearestRow (F.step N) (CI.softUpL.uc (atStep F μ N))) n := by
  rw [softUpBlockM, Finset.mem_filter] at hk
  have hnone := hk.2.1
  have hup := hk.2.2
  unfold compColumn
  unfold blockOf at hnone
  split_ifs at hnone with hex
  simp only [hex, dite_false, hup, ite_true]

/-- On `softLoBlockM CI Xs`, `compColumn` equals the staggered lower-edge `softColAt`. -/
lemma compColumn_softLo (CI : ChartInputs F K Kidx t0 m q U V cPC CPC) (spl : Fin CI.nb → ℝ)
    (μ : Par) (N : ℕ) (Xs : Fin (N + 1) → ℝ) {k : Fin (N + 1)}
    (hk : k ∈ softLoBlockM CI Xs) (n : ℤ) :
    compColumn CI spl μ N (Xs k) n =
      (-1 : ℝ) ^ n * softColAt CI.softLoL CI.softLoR (atStep F μ N) (-(Xs k)) N
        (nearestRow (F.step N) (CI.softLoL.uc (atStep F μ N))) n := by
  rw [softLoBlockM, Finset.mem_filter] at hk
  have hnone := hk.2.1
  have hlo := hk.2.2
  unfold compColumn
  unfold blockOf at hnone
  split_ifs at hnone with hex
  simp only [hex, dite_false, hlo, ite_false]

end BlocksAndFar

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.exists_hasMargin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.exists_hasMargin

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.bulkBlockM_near_and_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.bulkBlockM_near_and_far

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.softUpBlockM_near_and_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.softUpBlockM_near_and_far

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.softLoBlockM_near_and_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.softLoBlockM_near_and_far

end FormalResearch.JacobiEigenvectors.TheoremB

end
