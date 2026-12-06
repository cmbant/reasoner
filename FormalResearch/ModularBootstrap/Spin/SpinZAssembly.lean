module

public import FormalResearch.ModularBootstrap.Spin.SpinContMain

/-!
# SPIN-Z assembly: the sandwich of `isl:main`, conditional on the Part L lower bound

Paper II `spinning_integer_overview.tex`, Theorem ISL (`isl:main`).  The chain
`Delta^{Abar}(Omega_0^Z) <= Delta^B(Omega_{-eta}^Z) <= Delta_best^{spinless}(c)
<= n/Lambda_V + A_opt n^{1/3} + O(1)` is proved here from existing Lean (`spinDSD_cone`,
`corollary_E1_exact_gap`, `spinLiftTToR_mem_SpinTestClassJ`, `spinS4`); the lower end is the named
hypothesis `SpinZLowerBound` (Part L), which `spinZLowerBound_of_enclosures` (`SpinZL8Final`) proves from
`SpinZAuxEnclosure` and `SpinZEnclosures`; the forms conditional only on the enclosure structures are in
`SpinZL8Corollaries` (`isl_main_of_enclosures`).

* `spinIntSet a eta`: the closed integer-spin cone `Omega_{-eta}^Z` without the gap constraint
  (`t_L, t_R >= -eta a`, `t_L - t_R in Z`); its slices are `spinConeSlice (spinIntSet a eta) T`.
* `spinThrInf_int_le_certified`: `T^{Abar}(Omega_0^Z) <= T^B_{Omega_{-eta}^Z}` for every `eta >= 0`.
* `certifiedThr_Delta_best_le`: `Delta^B(Omega_{-eta}^Z) <= Delta_best^{spinless}` when `T^B > 0`.
* `isl_main_of_lower`: the sandwich for `C = B`, every `eta >= 0`, with attainment.  The statement for
  `C = Abar`, `0 <= eta < 1/2` (continuation `spinEvalWider` on the lattice) is `isl_main_Abar_of_lower`
  (`SpinZWider`); `isl:finite`(a) is `isl_finite_a_of_lower` (`SpinZFinite`).
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.Duality
open FormalResearch.ModularBootstrap.Spin

/-- The closed integer-spin set `{t_L, t_R >= -eta a, t_L - t_R in Z}` (`Omega_{-eta}^Z` of
`isl:main` before slicing by the gap). -/
def spinIntSet (a η : ℝ) : Set (ℝ × ℝ) :=
  {p | -(η * a) ≤ p.1 ∧ -(η * a) ≤ p.2 ∧ ∃ j : ℤ, p.1 - p.2 = j}

lemma isClosed_spinIntSet (a η : ℝ) : IsClosed (spinIntSet a η) := by
  have h1 : IsClosed {p : ℝ × ℝ | -(η * a) ≤ p.1} := isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {p : ℝ × ℝ | -(η * a) ≤ p.2} := isClosed_le continuous_const continuous_snd
  have h3 : IsClosed {p : ℝ × ℝ | ∃ j : ℤ, p.1 - p.2 = j} := by
    have : {p : ℝ × ℝ | ∃ j : ℤ, p.1 - p.2 = j} =
        (fun p : ℝ × ℝ => p.1 - p.2) ⁻¹' (Set.range ((↑) : ℤ → ℝ)) := by
      ext p; simp only [Set.mem_ofPred_eq, mem_preimage, mem_range]
      exact exists_congr fun j => eq_comm
    rw [this]
    exact Int.isClosedEmbedding_coe_real.isClosed_range.preimage
      (continuous_fst.sub continuous_snd)
  exact h1.inter (h2.inter h3)

lemma isSwapInvariantSet_spinIntSet (a η : ℝ) : IsSwapInvariantSet (spinIntSet a η) := by
  rintro p ⟨h1, h2, j, hj⟩
  exact ⟨h2, h1, -j, by simp only [Prod.fst_swap, Prod.snd_swap]; push_cast; linarith⟩

lemma spinIntSet_subset (a η : ℝ) : spinIntSet a η ⊆ spinConeB (η * a) :=
  fun _ h => ⟨h.1, h.2.1⟩

/-- Cone and class inclusion: a certified test feasible on `Omega_{-eta}^Z` lifts to a test of
`Abar` feasible on `Omega_0^Z`, so `T^{Abar}(Omega_0^Z) <= T^B_{Omega_{-eta}^Z}`. -/
theorem spinThrInf_int_le_certified {a η : ℝ} (ha : 2 ≤ a) (hη : 0 ≤ η) :
    spinThrInf (SpinTestClass a) integerSpinCone a ≤ spinCertifiedThr a (spinIntSet a η) ∅ := by
  have ha0 : 0 ≤ a := by linarith
  have hB : 0 ≤ η * a := mul_nonneg hη ha0
  have hne := certifiedThr_set_nonempty ha hB (isClosed_spinIntSet a η)
    (isSwapInvariantSet_spinIntSet a η) (spinIntSet_subset a η)
  unfold spinThrInf spinCertifiedThr
  refine csInf_le_csInf ⟨0, fun T hT => hT.1.le⟩ hne ?_
  rintro T ⟨hT0, Φ, hΦmem, hΦvac, hΦnn⟩
  refine ⟨hT0, spinLiftTToR Φ, (spinLiftTToR_mem_SpinTestClassJ ha hΦmem).base, hΦvac,
    fun p hp => ?_⟩
  have hmem : p ∈ (∅ : Set (ℝ × ℝ)) ∪ spinConeSlice (spinIntSet a η) T :=
    Or.inr ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2.1], hp.2⟩, hp.1.2.2⟩
  have heval : spinEvalT (spinLiftTToR Φ) p = Φ p := by
    unfold spinEvalT spinLiftTToR
    have hp1 : (Real.sqrt (2 * p.1)) ^ 2 / 2 = p.1 := by
      rw [Real.sq_sqrt (by linarith [hp.1.1])]; ring
    have hp2 : (Real.sqrt (2 * p.2)) ^ 2 / 2 = p.2 := by
      rw [Real.sq_sqrt (by linarith [hp.1.2.1])]; ring
    simp only [hp1, hp2]
  rw [heval]; exact hΦnn p hmem

/-- `Delta^B(Omega_{-eta}^Z) <= Delta_best^{spinless}(12 a)` once `T^B > 0`
(`spinDSD_cone` with `F = empty`, then `corollary_E1_exact_gap`). -/
theorem certifiedThr_Delta_best_le {a η : ℝ} (ha : 2 ≤ a) (hη : 0 ≤ η)
    (hpos : 0 < spinCertifiedThr a (spinIntSet a η) ∅)
    (hc : 12 * virasoroProblem.totalShift ≤ 12 * a) :
    spinDeltaBestReal a (spinIntSet a η) ≤ virasoroProblem.Delta_best (12 * a) := by
  have hB : 0 ≤ η * a := mul_nonneg hη (by linarith)
  obtain ⟨-, -, hcmp⟩ := spinDSD_cone ha hB (isClosed_spinIntSet a η)
    (isSwapInvariantSet_spinIntSet a η) (spinIntSet_subset a η) isCompact_empty
    (by intro p hp; exact absurd hp (Set.notMem_empty p)) (Set.empty_subset _) hpos
  rw [Set.image_empty, constrainedThreshold_empty] at hcmp
  have hTV : 0 < virasoroProblem.T_V (12 * a) := lt_of_lt_of_le hpos hcmp
  obtain ⟨-, -, -, hdel⟩ := corollary_E1_exact_gap hc hTV
  unfold spinDeltaBestReal
  rw [hdel]
  linarith

/-- **Part L lower bound (`spinnotes:L8`, `eq:L38`)**: `Delta_best^{Abar}(Omega_0^Z) >=
n/Lambda_V + (A_opt - eps) n^{1/3}` for every `eps > 0` and all large `c`, `n = c - 1`.  Proved from
`SpinZEnclosures` and `SpinZAuxEnclosure` as `spinZLowerBound_of_enclosures` (`SpinZL8Final`); the
theorems of this file take it as a hypothesis.  Nothing here assumes the conclusion of the sandwich below: the sandwich proves the
upper chain and attainment from it. -/
def SpinZLowerBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c →
    (c - 1) / lambdaV + (Aopt - ε) * (c - 1) ^ ((1 : ℝ) / 3) ≤ spinDeltaInt c

/-- **`isl:main` for the certified class `B`, conditional on `SpinZLowerBound`** (Paper II, Theorem
ISL).  For every `eta >= 0` there is `C_+` (independent of `eta`) such that for every `eps > 0` and
all large `c` (`n = c - 1`, `a = n/12`):
`n/Lambda_V + (A_opt - eps) n^{1/3} <= Delta^{Abar}(Omega_0^Z) <= Delta^B(Omega_{-eta}^Z) <=
Delta_best^{spinless}(c) <= n/Lambda_V + A_opt n^{1/3} + C_+`, and `T^B` is the greatest gap of a
crossing measure on `Omega_{-eta}^Z(tau)`, attained by a swap-invariant measure.  The `Abar`,
`eta < 1/2` middle term is `isl_main_Abar_of_lower` (`SpinZWider`). -/
theorem isl_main_of_lower (hL : SpinZLowerBound) {η : ℝ} (hη : 0 ≤ η) :
    ∃ Cp : ℝ, ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c →
      (c - 1) / lambdaV + (Aopt - ε) * (c - 1) ^ ((1 : ℝ) / 3) ≤ spinDeltaInt c ∧
      spinDeltaInt c ≤
        spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) η) ∧
      spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) η) ≤
        virasoroProblem.Delta_best (c - 1) ∧
      virasoroProblem.Delta_best (c - 1) ≤
        (c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3) + Cp ∧
      IsGreatest {τ : ℝ | 0 < τ ∧ Nonempty (SpinCrossingMeasureOn ((c - 1) / 12)
          ((∅ : Set (ℝ × ℝ)) ∪ spinConeSlice (spinIntSet ((c - 1) / 12) η) τ))}
        (spinCertifiedThr ((c - 1) / 12) (spinIntSet ((c - 1) / 12) η) ∅) ∧
      ∃ meas : SpinCrossingMeasureOn ((c - 1) / 12) ((∅ : Set (ℝ × ℝ)) ∪
          spinConeSlice (spinIntSet ((c - 1) / 12) η)
            (spinCertifiedThr ((c - 1) / 12) (spinIntSet ((c - 1) / 12) η) ∅)),
        IsSwapInvariantMeasure meas.ν := by
  obtain ⟨Cm, Cp, c₁, hCm, hCp, hc₁, hS4⟩ := spinS4
  refine ⟨Cp, fun ε hε => ?_⟩
  obtain ⟨c₀, hc₀⟩ := hL ε hε
  obtain ⟨c₀', hc₀'⟩ := hL Aopt FormalResearch.ModularBootstrap.FiveTerm.Aopt_pos
  refine ⟨max (max c₀ c₀') (max c₁ 40), fun c hc => ?_⟩
  have hcc₀ : c₀ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcc₀' : c₀' ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hcc₁ : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hc40 : 40 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  set a : ℝ := (c - 1) / 12 with ha_def
  have ha2 : 2 ≤ a := by rw [ha_def]; linarith
  have hshift : 12 * virasoroProblem.totalShift ≤ 12 * a := by
    rw [virasoroProblem_totalShift]; linarith
  have h12a : 12 * a = c - 1 := by rw [ha_def]; ring
  -- positivity of the integer-cone threshold from the lower bound at `eps = A_opt`
  have hlow0 := hc₀' c hcc₀'
  have hinv : 1 / lambdaV = xiBar + 1 / 12 := by rw [xiBar_eq_inv_lambdaV_sub]; ring
  have hlamb : (c - 1) / lambdaV = (c - 1) * (xiBar + 1 / 12) := by
    rw [div_eq_mul_one_div, hinv]
  have hxi := (xiBar_strict_bounds).1
  have hTpos : 0 < spinThrInf (SpinTestClass a) integerSpinCone a := by
    have hD : spinDeltaInt c = a + spinThrInf (SpinTestClass a) integerSpinCone a := rfl
    have : (c - 1) / lambdaV ≤ spinDeltaInt c := by simpa using hlow0
    rw [hlamb, hD, ha_def] at this
    nlinarith
  have hle := spinThrInf_int_le_certified (η := η) ha2 hη
  have hBpos : 0 < spinCertifiedThr a (spinIntSet a η) ∅ := lt_of_lt_of_le hTpos hle
  have hDint : spinDeltaInt c = a + spinThrInf (SpinTestClass a) integerSpinCone a := rfl
  have hup := certifiedThr_Delta_best_le ha2 hη hBpos hshift
  rw [h12a] at hup
  have hB : 0 ≤ η * a := mul_nonneg hη (by linarith)
  obtain ⟨hG, hmeas, -⟩ := spinDSD_cone ha2 hB (isClosed_spinIntSet a η)
    (isSwapInvariantSet_spinIntSet a η) (spinIntSet_subset a η) isCompact_empty
    (by intro p hp; exact absurd hp (Set.notMem_empty p)) (Set.empty_subset _) hBpos
  have h4 := hS4 (c := c) hcc₁
  obtain ⟨-, -, -, -, hvir, -⟩ := h4
  refine ⟨hc₀ c hcc₀, ?_, hup, hvir, hG, hmeas⟩
  unfold spinDeltaBestReal
  rw [hDint]
  linarith

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.isl_main_of_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.isl_main_of_lower

end FormalResearch.ModularBootstrap.Spin.SpinZ
