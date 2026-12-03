module

public import FormalResearch.ModularBootstrap.Spin.SpinContShellSetup

/-!
# Continuous-spin aggregated atomisation step (`int:cont-spin`, Step 2 `AggStep`)

Discharges `S.AggStep j` (`ShellInvStep.AggStep`) for `spinShellSetup` at every stage `j`:
* Calls `spinCellExtract_exists` (`SpinContCellExtract.lean`) for the stage-`j` cell extraction
  `μ_cell pq` (`pq ∈ spinShellCells T_log j`).
* Calls `spin_cell_moment_match` (`SpinContShellSetup.lean`) for exact bivariate polynomial
  moment-matching atomic proxies `σ_cell pq` and cell comparison `S.e γ ≤ S.C γ • S.e (S.γ' γ)`.
* Calls `cos2d_repair` (`SpinCos2DRepair.lean`) on `[a_L, a_L+2] × [a_R, a_R+2] ⊆ [0, R]^2`,
  bounds the total mass of `∑ μ_cell` via `S.lam_le_nu0` and `spin_2d_counting_bound`, and bounds
  the aggregated exterior repair density `|ϱ_tot| ≤ 2^{-(j+4)} δ W_{1/8}` via
  `spinCont_shell_asymp` and `spin_weighted_power_le`.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set Polynomial
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Duality
open FormalResearch.ModularBootstrap.Integrality

private lemma isIntAtomicOn_finset_sum {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : Set X} {ι : Type*} (s : Finset ι) (σ : ι → Measure X)
    (hσ : ∀ i ∈ s, ShellSetup.IsIntAtomicOn T (σ i)) :
    ShellSetup.IsIntAtomicOn T (∑ i ∈ s, σ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, by simp, by simp⟩
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hσ i (Finset.mem_insert_self i s)).add
        (ih fun k hk => hσ k (Finset.mem_insert_of_mem hk))

private lemma one_le_spinW18 (a : ℝ) (r : ℝ × ℝ) : 1 ≤ spinW18 a r := by
  unfold spinW18
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_cosh _) (Real.one_le_cosh _)

private lemma exp_le_two_mul_spinW18_fst {a : ℝ} (ha : 0 ≤ a) (r : ℝ × ℝ) :
    Real.exp (π / 2 * Real.sqrt a * r.1) ≤ 2 * spinW18 a r := by
  have hc1 : Real.exp (π / 2 * Real.sqrt a * r.1) ≤ 2 * Real.cosh (π / 2 * Real.sqrt a * r.1) := by
    rw [Real.cosh_eq]
    have hpos : 0 < Real.exp (-(π / 2 * Real.sqrt a * r.1)) := Real.exp_pos _
    linarith
  have hc2 : Real.cosh (π / 2 * Real.sqrt a * r.1) ≤ spinW18 a r := by
    unfold spinW18
    exact le_mul_of_one_le_right (Real.cosh_pos _).le (Real.one_le_cosh _)
  linarith [hc1, hc2]

private lemma exp_le_two_mul_spinW18_snd {a : ℝ} (ha : 0 ≤ a) (r : ℝ × ℝ) :
    Real.exp (π / 2 * Real.sqrt a * r.2) ≤ 2 * spinW18 a r := by
  have hc1 : Real.exp (π / 2 * Real.sqrt a * r.2) ≤ 2 * Real.cosh (π / 2 * Real.sqrt a * r.2) := by
    rw [Real.cosh_eq]
    have hpos : 0 < Real.exp (-(π / 2 * Real.sqrt a * r.2)) := Real.exp_pos _
    linarith
  have hc2 : Real.cosh (π / 2 * Real.sqrt a * r.2) ≤ spinW18 a r := by
    unfold spinW18
    exact le_mul_of_one_le_left (Real.cosh_pos _).le (Real.one_le_cosh _)
  linarith [hc1, hc2]

private lemma spin_repair_density_bound {a κ R : ℝ} (ha0 : 0 < a) (hκ : 1 / 2 ≤ κ)
    {j M : ℕ} (hM : 1 ≤ M) (hR0 : 0 ≤ R)
    (hInt : 96 * R ^ 2 * max 2 (256 * π ^ 2 * R ^ 4 * Real.exp (8 * π * R ^ 2)) *
        (27 * R * Real.exp (6 * π * a + 4 * π * Real.sqrt a * R)) *
        (2 * π * Real.exp 1 * R / ((M : ℝ) + 1)) ^ (M + 1) ≤
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (j + 4) * spinDelta a)
    (hDir : 48 * (27 * R * Real.exp (6 * π * a + 4 * π * Real.sqrt a * R)) *
        (4 / Real.sqrt a) ^ (M + 1) ≤
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (j + 4) * spinDelta a)
    {ι : Type*} (s : Finset ι) (ϱ : ι → ℝ × ℝ → ℝ) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (htot : ∑ i ∈ s, w i ≤ 27 * R * Real.exp (6 * π * a + 4 * π * Real.sqrt a * R))
    (hpt : ∀ i ∈ s, ∀ r : ℝ × ℝ, 0 ≤ r.1 → 0 ≤ r.2 → r ∉ cos2DBandSet R →
      |ϱ i r| ≤ 12 * w i *
          (min (1 : ℝ) ((2 * π * Real.exp 1 * r.1 / ((M : ℝ) + 1)) ^ (M + 1)) +
           min (1 : ℝ) ((2 * π * Real.exp 1 * r.2 / ((M : ℝ) + 1)) ^ (M + 1))) +
        96 * R ^ 2 * max 2 (256 * π ^ 2 * R ^ 4 * Real.exp (8 * π * R ^ 2)) *
          w i * (2 * π * Real.exp 1 * R / ((M : ℝ) + 1)) ^ (M + 1))
    {r : ℝ × ℝ} (hr1 : 0 ≤ r.1) (hr2 : 0 ≤ r.2) (hr_out : r ∉ cos2DBandSet R) :
    |∑ i ∈ s, ϱ i r| ≤ (1 / 2 : ℝ) ^ (j + 4) * (κ * spinDelta a) * spinW18 a r := by
  have hδ0 : 0 ≤ spinDelta a := (spinDelta_pos ha0).le
  have hW1 : 1 ≤ spinW18 a r := one_le_spinW18 a r
  let m : ℕ := M + 1
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  let A_dir : ℝ :=
    min (1 : ℝ) ((2 * π * Real.exp 1 * r.1 / (m : ℝ)) ^ m) +
    min (1 : ℝ) ((2 * π * Real.exp 1 * r.2 / (m : ℝ)) ^ m)
  let B_int : ℝ :=
    96 * R ^ 2 * max 2 (256 * π ^ 2 * R ^ 4 * Real.exp (8 * π * R ^ 2)) *
      (2 * π * Real.exp 1 * R / (m : ℝ)) ^ m
  have hA_nn : 0 ≤ A_dir := add_nonneg
    (le_min zero_le_one (by positivity)) (le_min zero_le_one (by positivity))
  have hB_nn : 0 ≤ B_int := by dsimp [B_int]; positivity
  have htot_nn : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hw
  have hsum_le : |∑ i ∈ s, ϱ i r| ≤ 12 * (∑ i ∈ s, w i) * A_dir + B_int * (∑ i ∈ s, w i) := by
    calc |∑ i ∈ s, ϱ i r|
        ≤ ∑ i ∈ s, |ϱ i r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s, (12 * w i * A_dir + B_int * w i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          simpa [m, A_dir, B_int, mul_assoc, mul_left_comm, mul_comm] using hpt i hi r hr1 hr2 hr_out
      _ = ∑ i ∈ s, (12 * w i * A_dir) + ∑ i ∈ s, (B_int * w i) := Finset.sum_add_distrib
      _ = 12 * (∑ i ∈ s, w i) * A_dir + B_int * (∑ i ∈ s, w i) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  have hA_bd : A_dir ≤ 4 * (4 / Real.sqrt a) ^ m * spinW18 a r := by
    have hp1 := (min_le_right 1 _).trans (spin_weighted_power_le ha0 hr1 hm1)
    have hp2 := (min_le_right 1 _).trans (spin_weighted_power_le ha0 hr2 hm1)
    have hw1 := exp_le_two_mul_spinW18_fst ha0.le r
    have hw2 := exp_le_two_mul_spinW18_snd ha0.le r
    have hpow_nn : 0 ≤ (4 / Real.sqrt a) ^ m := by positivity
    have hb1 : (4 / Real.sqrt a) ^ m * Real.exp (π / 2 * Real.sqrt a * r.1) ≤
        (4 / Real.sqrt a) ^ m * (2 * spinW18 a r) := mul_le_mul_of_nonneg_left hw1 hpow_nn
    have hb2 : (4 / Real.sqrt a) ^ m * Real.exp (π / 2 * Real.sqrt a * r.2) ≤
        (4 / Real.sqrt a) ^ m * (2 * spinW18 a r) := mul_le_mul_of_nonneg_left hw2 hpow_nn
    dsimp [A_dir]; linarith [hp1, hp2, hb1, hb2]
  have h_dir_bd : 12 * (∑ i ∈ s, w i) * A_dir ≤
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (j + 4) * (κ * spinDelta a) * spinW18 a r := by
    calc 12 * (∑ i ∈ s, w i) * A_dir
        ≤ 12 * (27 * R * Real.exp (6 * π * a + 4 * π * Real.sqrt a * R)) *
            (4 * (4 / Real.sqrt a) ^ m * spinW18 a r) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left htot (by norm_num)) hA_bd hA_nn (by positivity)
      _ = (48 * (27 * R * Real.exp (6 * π * a + 4 * π * Real.sqrt a * R)) *
            (4 / Real.sqrt a) ^ (M + 1)) * spinW18 a r := by dsimp [m]; ring
      _ ≤ ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (j + 4) * spinDelta a) * spinW18 a r :=
          mul_le_mul_of_nonneg_right hDir (spinW18_nonneg a r)
      _ ≤ ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (j + 4) * (κ * spinDelta a)) * spinW18 a r := by
          refine mul_le_mul_of_nonneg_right ?_ (spinW18_nonneg a r)
          have h12 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * κ := by linarith only [hκ]
          have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 4) := by positivity
          calc (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (j + 4) * spinDelta a
              ≤ ((1 / 2 : ℝ) * κ) * (1 / 2 : ℝ) ^ (j + 4) * spinDelta a := by gcongr
            _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (j + 4) * (κ * spinDelta a) := by ring
      _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (j + 4) * (κ * spinDelta a) * spinW18 a r := by ring
  have h_int_bd : B_int * (∑ i ∈ s, w i) ≤
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (j + 4) * (κ * spinDelta a) * spinW18 a r := by
    calc B_int * (∑ i ∈ s, w i)
        ≤ B_int * (27 * R * Real.exp (6 * π * a + 4 * π * Real.sqrt a * R)) :=
          mul_le_mul_of_nonneg_left htot hB_nn
      _ = 96 * R ^ 2 * max 2 (256 * π ^ 2 * R ^ 4 * Real.exp (8 * π * R ^ 2)) *
            (27 * R * Real.exp (6 * π * a + 4 * π * Real.sqrt a * R)) *
            (2 * π * Real.exp 1 * R / ((M : ℝ) + 1)) ^ (M + 1) := by
          dsimp [B_int, m]; push_cast; ring
      _ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (j + 4) * spinDelta a := hInt
      _ ≤ ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (j + 4) * (κ * spinDelta a)) * 1 := by
          have h12 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * κ := by linarith only [hκ]
          have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 4) := by positivity
          rw [mul_one]
          calc (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (j + 4) * spinDelta a
              ≤ ((1 / 2 : ℝ) * κ) * (1 / 2 : ℝ) ^ (j + 4) * spinDelta a := by gcongr
            _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (j + 4) * (κ * spinDelta a) := by ring
      _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (j + 4) * (κ * spinDelta a) * spinW18 a r := by
          refine mul_le_mul_of_nonneg_left hW1 ?_
          have : 0 ≤ κ := by linarith only [hκ]
          positivity
  linarith only [hsum_le, h_dir_bd, h_int_bd]

/-- Discharging `S.AggStep j` at every stage `j` under `spinCont_shell_asymp`. -/
lemma spinShellSetup_aggStep {a₄ a T_log κ : ℝ} (ha4096 : 4096 ≤ a₄) (ha : a₄ ≤ a)
    (hT_lo : (1 / 10 : ℝ) * a ≤ T_log) (hT_hi : T_log ≤ a)
    (hκ0 : 1 / 2 ≤ κ) (hκ1 : κ ≤ 1)
    (hasymp : ∀ {a' T' : ℝ}, a₄ ≤ a' → (1 / 10 : ℝ) * a' ≤ T' → T' ≤ a' →
      (3 / 2 : ℝ) ≤ T' ∧
      (∀ (k : ℕ), 1 ≤ k →
        let R := spinTildeR T' k
        let M := spinMk a' R
        let h := spinShellH T' k
        let r_prev := spinShellR T' (k - 1)
        1 ≤ M ∧
        (∀ r : ℝ × ℝ, r_prev ≤ max r.1 r.2 → 2 * T' - 1 ≤ r.1 ^ 2 + r.2 ^ 2 →
          0 ≤ r.1 → 0 ≤ r.2 →
          32 * ((M : ℝ) + 1) ^ 6 * Real.sqrt ((M : ℝ) + 1) ≤
            (1 / 2 : ℝ) * (spinDelta a' * h ^ 2 / 16) * spinW18 a' r) ∧
        96 * R ^ 2 * max 2 (256 * π ^ 2 * R ^ 4 * Real.exp (8 * π * R ^ 2)) *
            (27 * R * Real.exp (6 * π * a' + 4 * π * Real.sqrt a' * R)) *
            (2 * π * Real.exp 1 * R / ((M : ℝ) + 1)) ^ (M + 1) ≤
          (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 3) * spinDelta a' ∧
        48 * (27 * R * Real.exp (6 * π * a' + 4 * π * Real.sqrt a' * R)) *
            (4 / Real.sqrt a') ^ (M + 1) ≤
          (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 3) * spinDelta a'))
    (ν₀ : SpinCrossingMeasureOn a (staircaseT T_log))
    (hres : ENNReal.ofReal (spinDelta a) • ((rhoStairR a T_log).map spinSquareMap) ≤ ν₀.ν)
    {j : ℕ} {Sg lam : Measure ↥(staircaseR T_log)}
    (hinv : (spinShellSetup (ha4096.trans ha)
      (by linarith only [(hasymp ha hT_lo hT_hi).1]) (by linarith only [hκ0]) hκ1 ν₀ hres).Inv j Sg lam) :
    ∃ σ μ Rp Rm : Measure ↥(staircaseR T_log),
      (spinShellSetup (ha4096.trans ha)
        (by linarith only [(hasymp ha hT_lo hT_hi).1]) (by linarith only [hκ0]) hκ1 ν₀ hres).AggStep
        j lam σ μ Rp Rm := by
  have ha0 : 0 < a := by linarith only [ha4096, ha]
  have ha2 : 2 ≤ a := by linarith only [ha4096, ha]
  have hT32 : (3 / 2 : ℝ) ≤ T_log := (hasymp ha hT_lo hT_hi).1
  have hT1 : 1 ≤ T_log := by linarith only [hT32]
  have hT0 : 0 < T_log := by linarith only [hT32]
  have hκ_pos : 0 < κ := by linarith only [hκ0]
  set S := spinShellSetup (ha4096.trans ha) hT1 hκ_pos hκ1 ν₀ hres
  haveI : SigmaFinite S.ν0 := sigmaFinite_spinShellSetup_nu0 _ _ _ _ _ _
  have hcX : IsClosed (staircaseR T_log) := isClosed_staircaseR hT0
  have hembX : MeasurableEmbedding (Subtype.val : ↥(staircaseR T_log) → ℝ × ℝ) :=
    MeasurableEmbedding.subtype_coe hcX.measurableSet
  obtain ⟨hM1, hFloor_pt, hInt_asymp, hDir_asymp⟩ := (hasymp ha hT_lo hT_hi).2 (j + 1) (by omega)
  set R : ℝ := spinTildeR T_log (j + 1)
  set M : ℕ := spinMk a R
  set h : ℝ := spinShellH T_log (j + 1)
  have hh0 : 0 < h := spinShellH_pos hT0 (j + 1)
  have hh1 : h ≤ 1 := spinShellH_le_one hT1 (j + 1)
  have hR2 : 2 ≤ R := spinTildeR_ge_two hT1 (j + 1)
  have hR0 : 0 < R := by linarith only [hR2]
  have hrj2_le_R : spinShellR T_log (j + 2) ≤ R := le_max_right _ _
  have hclosed_T : ∀ pq ∈ spinShellCells T_log j, ∀ r ∈ spinClosedCell h pq,
      spinShellR T_log j ≤ max r.1 r.2 ∧ 2 * T_log - 1 ≤ r.1 ^ 2 + r.2 ^ 2 ∧ 0 ≤ r.1 ∧ 0 ≤ r.2 := by
    intro pq hpq r hr
    have hrX : r ∈ staircaseR T_log := spinClosedCell_subset_staircaseR hT0 (mem_spinShellCells_iff.mp hpq).2 hh0 hr
    have hq := staircaseR_subset_quadrant hT0 hrX
    have hT_sub := staircaseT_subset_liouvilleCone hT1 ⟨r, hrX, rfl⟩
    have h2T : 2 * T_log - 1 ≤ r.1 ^ 2 + r.2 ^ 2 := by
      have hsum := hT_sub.2.2
      change T_log - 1 / 2 ≤ r.1 ^ 2 / 2 + r.2 ^ 2 / 2 at hsum
      linarith
    have hrj_eq : spinShellR T_log j = (spinShellM0 T_log j : ℝ) * h := spinShellR_j_eq_m0 hT1 j
    have hmax := (mem_spinShellCells_iff.mp hpq).1
    have hrj_le : spinShellR T_log j ≤ max r.1 r.2 := by
      rcases le_max_iff.mp hmax.ge with hp | hq_m
      · have : (spinShellM0 T_log j : ℝ) ≤ (pq.1 : ℝ) := by exact_mod_cast hp
        calc spinShellR T_log j = (spinShellM0 T_log j : ℝ) * h := hrj_eq
          _ ≤ (pq.1 : ℝ) * h := by gcongr
          _ ≤ r.1 := hr.1.1
          _ ≤ max r.1 r.2 := le_max_left _ _
      · have : (spinShellM0 T_log j : ℝ) ≤ (pq.2 : ℝ) := by exact_mod_cast hq_m
        calc spinShellR T_log j = (spinShellM0 T_log j : ℝ) * h := hrj_eq
          _ ≤ (pq.2 : ℝ) * h := by gcongr
          _ ≤ r.2 := hr.2.1
          _ ≤ max r.1 r.2 := le_max_right _ _
    exact ⟨hrj_le, h2T, hq.1, hq.2⟩
  have hM_avail : ∀ pq ∈ spinShellCells T_log j,
      1 ≤ ((ENNReal.ofReal ((1 / 16 : ℝ) * (κ * spinDelta a)) •
        (rhoStairR a T_log).comap (Subtype.val : ↥(staircaseR T_log) → ℝ × ℝ))
        (Subtype.val ⁻¹' spinCell h (pq.1 + 1, pq.2 + 1))).toReal := by
    intro pq hpq
    have hcell_sub : spinCell h (pq.1 + 1, pq.2 + 1) ⊆ staircaseR T_log :=
      spinCell_succ_subset_staircaseR hT0 (mem_spinShellCells_iff.mp hpq).2 hh0 1 1
    have hm_cell : MeasurableSet (spinCell h (pq.1 + 1, pq.2 + 1)) := measurableSet_spinCell h _
    have hvol : volume (spinCell h (pq.1 + 1, pq.2 + 1)) = ENNReal.ofReal (h ^ 2) := by
      unfold spinCell
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
        ← ENNReal.ofReal_mul (by linarith)]
      congr 1; push_cast; ring
    have hlow : (1 : ℝ≥0∞) ≤
        (ENNReal.ofReal ((1 / 16 : ℝ) * (κ * spinDelta a)) •
          (rhoStairR a T_log).comap (Subtype.val : ↥(staircaseR T_log) → ℝ × ℝ))
          ((Subtype.val : ↥(staircaseR T_log) → ℝ × ℝ) ⁻¹' spinCell h (pq.1 + 1, pq.2 + 1)) := by
      rw [smul_apply, smul_eq_mul, hembX.comap_apply,
        Set.image_preimage_eq_iff.mpr (by simpa [Subtype.range_coe] using hcell_sub),
        rhoStairR, withDensity_apply _ hm_cell, Measure.restrict_restrict hm_cell,
        inter_eq_left.mpr hcell_sub,
        ← lintegral_const_mul _ (by unfold spinW18; fun_prop : Measurable fun r => ENNReal.ofReal (spinW18 a r))]
      have hconst_1 : (1 : ℝ≥0∞) =
          ∫⁻ _ in spinCell h (pq.1 + 1, pq.2 + 1), ENNReal.ofReal (1 / h ^ 2) := by
        rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul (by positivity),
          one_div_mul_cancel (pow_ne_zero 2 hh0.ne'), ENNReal.ofReal_one]
      rw [hconst_1]
      refine setLIntegral_mono' hm_cell fun r hr => ?_
      rw [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 / 16 * (κ * spinDelta a) from
        mul_nonneg (by norm_num) (mul_nonneg hκ_pos.le (spinDelta_pos ha0).le))]
      refine ENNReal.ofReal_le_ofReal ?_
      obtain ⟨⟨hr1, hr2⟩, ⟨hr3, hr4⟩⟩ := hr
      push_cast at hr1 hr2 hr3 hr4
      have hmem : r ∈ spinClosedCell h pq :=
        ⟨⟨by linarith only [hr1, hh0], by linarith only [hr2, hh0]⟩,
          ⟨by linarith only [hr3, hh0], by linarith only [hr4, hh0]⟩⟩
      have hb := hclosed_T pq hpq r hmem
      have hFl := hFloor_pt r hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
      have hM_ge : (1 : ℝ) ≤ 32 * ((M : ℝ) + 1) ^ 6 * Real.sqrt ((M : ℝ) + 1) := by
        have hM1r : (1 : ℝ) ≤ M := by exact_mod_cast hM1
        have hs : (1 : ℝ) ≤ Real.sqrt ((M : ℝ) + 1) := Real.one_le_sqrt.mpr (by linarith)
        nlinarith [pow_le_pow_left₀ zero_le_one (by linarith : (1 : ℝ) ≤ (M : ℝ) + 1) 6]
      rw [div_le_iff₀ (sq_pos_of_pos hh0)]
      have hWnn := spinW18_nonneg a r
      have hδnn := (spinDelta_pos ha0).le
      have h1 : 1 ≤ (1 / 2 : ℝ) * (spinDelta a * h ^ 2 / 16) * spinW18 a r := hM_ge.trans hFl
      have h2 : (1 / 2 : ℝ) * (spinDelta a * h ^ 2 / 16) * spinW18 a r ≤
          ((1 / 16 : ℝ) * (κ * spinDelta a) * spinW18 a r) * h ^ 2 := by
        have heq : (1 / 2 : ℝ) * (spinDelta a * h ^ 2 / 16) * spinW18 a r =
            ((1 / 16 : ℝ) * ((1 / 2 : ℝ) * spinDelta a) * spinW18 a r) * h ^ 2 := by ring
        rw [heq]; gcongr
      exact h1.trans h2
    have hlt_top : (ENNReal.ofReal ((1 / 16 : ℝ) * (κ * spinDelta a)) •
        (rhoStairR a T_log).comap (Subtype.val : ↥(staircaseR T_log) → ℝ × ℝ))
        ((Subtype.val : ↥(staircaseR T_log) → ℝ × ℝ) ⁻¹' spinCell h (pq.1 + 1, pq.2 + 1)) < ∞ := by
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      have hc_box := spinShellSetup_box_lt_top (ha4096.trans ha) hT1 hκ_pos hκ1 ν₀ hres
        (spinShellR T_log (j + 2)) (by
          exact (spinShellR_strictMono hT1).monotone (Nat.zero_le _) |>.trans'
            (by rw [spinShellR_zero]; exact mul_nonneg (Nat.cast_nonneg _) (spinH0_pos hT0).le))
      have hrho_lt : (rhoStairR a T_log).comap (Subtype.val : ↥(staircaseR T_log) → ℝ × ℝ)
          ((Subtype.val : ↥(staircaseR T_log) → ℝ × ℝ) ⁻¹' (Icc 0 (spinShellR T_log (j + 2)) ×ˢ
            Icc 0 (spinShellR T_log (j + 2)))) < ∞ := by
        have hle := Measure.le_iff'.1 S.rho_le_nu0
          (Subtype.val ⁻¹' (Icc 0 (spinShellR T_log (j + 2)) ×ˢ Icc 0 (spinShellR T_log (j + 2))))
        rw [smul_apply, smul_eq_mul] at hle
        exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc_box)
      refine lt_of_le_of_lt (measure_mono ?_) hrho_lt
      intro x hx
      have hstep2 := spinShellR_step_twice_le hT1 j
      have hmax := (mem_spinShellCells_iff.mp hpq).1
      have hp_le : (pq.1 : ℝ) ≤ spinShellM0 T_log j := by exact_mod_cast le_trans (le_max_left _ _) hmax.le
      have hq_le : (pq.2 : ℝ) ≤ spinShellM0 T_log j := by exact_mod_cast le_trans (le_max_right _ _) hmax.le
      refine ⟨⟨(by positivity : (0 : ℝ) ≤ ((pq.1 + 1 : ℕ) : ℝ) * h).trans hx.1.1, ?_⟩,
        ⟨(by positivity : (0 : ℝ) ≤ ((pq.2 + 1 : ℕ) : ℝ) * h).trans hx.2.1, ?_⟩⟩
      · calc x.1.1 ≤ (((pq.1 + 1 : ℕ) : ℝ) + 1) * h := hx.1.2.le
          _ ≤ ((spinShellM0 T_log j : ℝ) + 2) * h := by
            push_cast; exact mul_le_mul_of_nonneg_right (by linarith only [hp_le]) hh0.le
          _ ≤ spinShellR T_log (j + 2) := hstep2
      · calc x.1.2 ≤ (((pq.2 + 1 : ℕ) : ℝ) + 1) * h := hx.2.2.le
          _ ≤ ((spinShellM0 T_log j : ℝ) + 2) * h := by
            push_cast; exact mul_le_mul_of_nonneg_right (by linarith only [hq_le]) hh0.le
          _ ≤ spinShellR T_log (j + 2) := hstep2
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_le_toReal (by simp) hlt_top.ne).mpr hlow
  have hlam_fin : lam (Subtype.val ⁻¹' (Icc 0 (spinShellR T_log (j + 2)) ×ˢ
      Icc 0 (spinShellR T_log (j + 2)))) < ∞ := by
    have hle := Measure.le_iff'.1 (S.lam_le_nu0 hinv)
      (Subtype.val ⁻¹' (Icc 0 (spinShellR T_log (j + 2)) ×ˢ Icc 0 (spinShellR T_log (j + 2))))
    rw [smul_apply, smul_eq_mul] at hle
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (spinShellSetup_box_lt_top (ha4096.trans ha) hT1 hκ_pos hκ1 ν₀ hres
        (spinShellR T_log (j + 2)) (by
          exact (spinShellR_strictMono hT1).monotone (Nat.zero_le _) |>.trans'
            (by rw [spinShellR_zero]; exact mul_nonneg (Nat.cast_nonneg _) (spinH0_pos hT0).le))))
  have hshell0 : ∀ A : Set ↥(staircaseR T_log), MeasurableSet A →
      A ⊆ Subtype.val ⁻¹' (Iio (spinShellR T_log (j + 1)) ×ˢ Iio (spinShellR T_log (j + 1)) \
        Iio (spinShellR T_log j) ×ˢ Iio (spinShellR T_log j)) →
      (ENNReal.ofReal ((5 / 8 : ℝ) * (κ * spinDelta a)) • (rhoStairR a T_log).comap Subtype.val) A ≤
        lam A := fun A hA hAs => by
    have hAs_shell : A ⊆ S.shell j := by
      intro x hx
      have hΩj : S.Ω j = Subtype.val ⁻¹' (Iio (spinShellR T_log j) ×ˢ Iio (spinShellR T_log j)) :=
        spinΩ_eq (ha4096.trans ha) hT1 hκ_pos hκ1 ν₀ hres j
      have hΩj1 : S.Ω (j + 1) =
          Subtype.val ⁻¹' (Iio (spinShellR T_log (j + 1)) ×ˢ Iio (spinShellR T_log (j + 1))) :=
        spinΩ_eq (ha4096.trans ha) hT1 hκ_pos hκ1 ν₀ hres (j + 1)
      change x ∈ S.Ω (j + 1) \ S.Ω j
      rw [hΩj, hΩj1]
      exact hAs hx
    exact hinv.2.2.2.1 A hA hAs_shell
  have hE0 : ∀ A : Set ↥(staircaseR T_log), MeasurableSet A →
      A ⊆ (Subtype.val ⁻¹' (Iio (spinShellR T_log (j + 1)) ×ˢ Iio (spinShellR T_log (j + 1))))ᶜ →
      (ENNReal.ofReal (defaultCE j * (κ * spinDelta a)) • (rhoStairR a T_log).comap Subtype.val) A ≤ lam A :=
    fun A hA hAs => by
      have hAs_E : A ⊆ (S.Ω (j + 1))ᶜ := by
        rw [spinΩ_eq (ha4096.trans ha) hT1 hκ_pos hκ1 ν₀ hres (j + 1)]
        exact hAs
      have h := hinv.2.2.2.2.1 A hA hAs_E
      rw [S.cE_eq_default (fun _ => rfl) j] at h
      exact h
  obtain ⟨ext⟩ := spinCellExtract_exists ha2 hT1 hκ_pos j lam hlam_fin hshell0 hE0 hM_avail
  let μ_sum : Measure ↥(staircaseR T_log) := ∑ pq ∈ spinShellCells T_log j, ext.μ_cell pq
  have hmatch_all : ∀ pq ∈ spinShellCells T_log j,
      ∃ (κ_i : Type) (_ : Fintype κ_i) (pts : κ_i → ↥(staircaseR T_log)) (d : κ_i → ℕ),
        (∀ i, 1 ≤ d i ∧ pts i ∈ closure (S.Ω (j + 2)) \ S.Ω j ∧
          (pts i).1 ∈ spinClosedCell h pq) ∧
        (∀ P Q : ℝ[X], P.degree ≤ M → Q.degree ≤ M →
          ∫ p : ℝ × ℝ, P.eval p.1 * Q.eval p.2 ∂(∑ i, (d i : ℝ≥0∞) • Measure.dirac (pts i).1) =
            ∫ p : ℝ × ℝ, P.eval p.1 * Q.eval p.2 ∂((ext.μ_cell pq).map Subtype.val)) ∧
        (∀ γ : S.Γ,
          ∫⁻ x, ENNReal.ofReal (S.e γ x) ∂(∑ i, (d i : ℝ≥0∞) • Measure.dirac (pts i)) ≤
            ENNReal.ofReal (S.C γ) * ∫⁻ x, ENNReal.ofReal (S.e (S.γ' γ) x) ∂(ext.μ_cell pq)) :=
    fun pq hpq => by
      haveI := ext.hfin pq hpq
      exact spin_cell_moment_match (ha4096.trans ha) hT1 hκ_pos hκ1 ν₀ hres hκ0 hM1 hpq
        (ext.hN_pos pq hpq) (ext.hmass pq hpq) (ext.hsupp pq hpq) (ext.hfloor pq hpq)
        fun r hr => hFloor_pt r (hclosed_T pq hpq r hr).1 (hclosed_T pq hpq r hr).2.1
          (hclosed_T pq hpq r hr).2.2.1 (hclosed_T pq hpq r hr).2.2.2
  classical
  choose κ_i fκ_i pts_i d_i hpts_i hmom_i hcomp_i using hmatch_all
  let σ_cell : (pq : ℕ × ℕ) → Measure ↥(staircaseR T_log) := fun pq =>
    if hpq : pq ∈ spinShellCells T_log j then
      ∑ i : κ_i pq hpq, (d_i pq hpq i : ℝ≥0∞) • Measure.dirac (pts_i pq hpq i)
    else 0
  let σ_R : (pq : ℕ × ℕ) → Measure (ℝ × ℝ) := fun pq =>
    if hpq : pq ∈ spinShellCells T_log j then
      ∑ i : κ_i pq hpq, (d_i pq hpq i : ℝ≥0∞) • Measure.dirac (pts_i pq hpq i).1
    else 0
  let σ_sum : Measure ↥(staircaseR T_log) := ∑ pq ∈ spinShellCells T_log j, σ_cell pq
  have hσ_atom : ShellSetup.IsIntAtomicOn (closure (S.Ω (j + 2)) \ S.Ω j) σ_sum := by
    refine isIntAtomicOn_finset_sum _ σ_cell fun pq hpq => ?_
    simp only [σ_cell, hpq, ↓reduceDIte]
    exact ⟨κ_i pq hpq, fκ_i pq hpq, pts_i pq hpq, d_i pq hpq,
      fun i => ⟨(hpts_i pq hpq i).1, (hpts_i pq hpq i).2.1⟩, rfl⟩
  have hμ_fin : IsFiniteMeasure μ_sum := by
    have : ∀ pq ∈ spinShellCells T_log j, IsFiniteMeasure (ext.μ_cell pq) := fun pq hpq => ext.hfin pq hpq
    refine ⟨?_⟩
    dsimp [μ_sum]
    rw [spin_finset_sum_measure_apply]
    exact ENNReal.sum_lt_top.2 fun pq hpq => lt_top_iff_ne_top.2 (@measure_ne_top _ _ _ (ext.hfin pq hpq) univ)
  have hclosed_box_R : ∀ pq ∈ spinShellCells T_log j,
      spinClosedCell h pq ⊆ Icc 0 R ×ˢ Icc 0 R := fun pq hpq r hr => by
    have hstep2 := spinShellR_step_twice_le hT1 j
    have hmax := (mem_spinShellCells_iff.mp hpq).1
    have hp_le : (pq.1 : ℝ) ≤ spinShellM0 T_log j := by exact_mod_cast le_trans (le_max_left _ _) hmax.le
    have hq_le : (pq.2 : ℝ) ≤ spinShellM0 T_log j := by exact_mod_cast le_trans (le_max_right _ _) hmax.le
    refine ⟨⟨(mul_nonneg (Nat.cast_nonneg _) hh0.le).trans hr.1.1, ?_⟩,
      ⟨(mul_nonneg (Nat.cast_nonneg _) hh0.le).trans hr.2.1, ?_⟩⟩
    · calc r.1 ≤ ((pq.1 : ℝ) + 2) * h := hr.1.2
        _ ≤ ((spinShellM0 T_log j : ℝ) + 2) * h := by gcongr
        _ ≤ spinShellR T_log (j + 2) := hstep2
        _ ≤ R := hrj2_le_R
    · calc r.2 ≤ ((pq.2 : ℝ) + 2) * h := hr.2.2
        _ ≤ ((spinShellM0 T_log j : ℝ) + 2) * h := by gcongr
        _ ≤ spinShellR T_log (j + 2) := hstep2
        _ ≤ R := hrj2_le_R
  have hrepair_all : ∀ pq ∈ spinShellCells T_log j,
      ∃ ϱ : ℝ × ℝ → ℝ, Continuous ϱ ∧
        (∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
          IntegrableOn (fun r : ℝ × ℝ => Real.exp (-π * (βL * r.1 ^ 2 + βR * r.2 ^ 2)) * |ϱ r|)
            (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) \ cos2DBandSet R) ∧
          IntegrableOn (fun r : ℝ × ℝ => Real.exp (-π * (r.1 ^ 2 / βL + r.2 ^ 2 / βR)) * |ϱ r|)
            (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) \ cos2DBandSet R) ∧
          (∫ p : ℝ × ℝ, spinThermalX βL βR (p.1 ^ 2 / 2) (p.2 ^ 2 / 2) ∂(σ_R pq) -
            ∫ p : ℝ × ℝ, spinThermalX βL βR (p.1 ^ 2 / 2) (p.2 ^ 2 / 2)
              ∂((ext.μ_cell pq).map Subtype.val) +
            ∫ r in (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) \ cos2DBandSet R),
              spinThermalX βL βR (r.1 ^ 2 / 2) (r.2 ^ 2 / 2) * ϱ r = 0)) ∧
        (∀ {r : ℝ × ℝ}, 0 ≤ r.1 → 0 ≤ r.2 → r ∉ cos2DBandSet R →
          |ϱ r| ≤ 12 * ((σ_R pq).real univ + ((ext.μ_cell pq).map Subtype.val).real univ) *
              (min (1 : ℝ) ((2 * π * Real.exp 1 * r.1 / ((M : ℝ) + 1)) ^ (M + 1)) +
               min (1 : ℝ) ((2 * π * Real.exp 1 * r.2 / ((M : ℝ) + 1)) ^ (M + 1))) +
            96 * R ^ 2 * max 2 (256 * π ^ 2 * R ^ 4 * Real.exp (8 * π * R ^ 2)) *
              ((σ_R pq).real univ + ((ext.μ_cell pq).map Subtype.val).real univ) *
              (2 * π * Real.exp 1 * R / ((M : ℝ) + 1)) ^ (M + 1)) := by
    intro pq hpq
    let aL : ℝ := min ((pq.1 : ℝ) * h) (R - 2)
    let aR : ℝ := min ((pq.2 : ℝ) * h) (R - 2)
    have hcell_sub_sq : spinClosedCell h pq ⊆ Icc aL (aL + 2) ×ˢ Icc aR (aR + 2) := fun r hr => by
      have hbox := hclosed_box_R pq hpq hr
      have haL1 : aL ≤ r.1 := (min_le_left _ _).trans hr.1.1
      have haL2 : r.1 ≤ aL + 2 := by
        rcases le_total ((pq.1 : ℝ) * h) (R - 2) with hmin | hmin
        · have : aL = (pq.1 : ℝ) * h := min_eq_left hmin
          rw [this]; linarith [hr.1.2, hh1]
        · have : aL = R - 2 := min_eq_right hmin
          rw [this]; linarith [hbox.1.2]
      have haR1 : aR ≤ r.2 := (min_le_left _ _).trans hr.2.1
      have haR2 : r.2 ≤ aR + 2 := by
        rcases le_total ((pq.2 : ℝ) * h) (R - 2) with hmin | hmin
        · have : aR = (pq.2 : ℝ) * h := min_eq_left hmin
          rw [this]; linarith [hr.2.2, hh1]
        · have : aR = R - 2 := min_eq_right hmin
          rw [this]; linarith [hbox.2.2]
      exact ⟨⟨haL1, haL2⟩, ⟨haR1, haR2⟩⟩
    haveI : IsFiniteMeasure (σ_R pq) := by
      simp only [σ_R, hpq, ↓reduceDIte]
      have : ∀ i : κ_i pq hpq,
          IsFiniteMeasure ((d_i pq hpq i : ℝ≥0∞) • Measure.dirac (pts_i pq hpq i).1) :=
        fun _ => ⟨by simp⟩
      infer_instance
    haveI : IsFiniteMeasure ((ext.μ_cell pq).map Subtype.val) :=
      haveI := ext.hfin pq hpq
      Measure.isFiniteMeasure_map _ Subtype.val
    have hσ_supp : (σ_R pq) (Icc aL (aL + 2) ×ˢ Icc aR (aR + 2))ᶜ = 0 := by
      simp only [σ_R, hpq, ↓reduceDIte, spin_finset_sum_measure_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_Icc.prod measurableSet_Icc).compl]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hin : (pts_i pq hpq i).1 ∈ Icc aL (aL + 2) ×ˢ Icc aR (aR + 2) :=
        hcell_sub_sq (hpts_i pq hpq i).2.2
      rw [Set.indicator_of_notMem (show (pts_i pq hpq i).1 ∉ (Icc aL (aL + 2) ×ˢ Icc aR (aR + 2))ᶜ from
        fun hc => hc hin), mul_zero]
    have hμ_supp : ((ext.μ_cell pq).map Subtype.val) (Icc aL (aL + 2) ×ˢ Icc aR (aR + 2))ᶜ = 0 := by
      rw [Measure.map_apply measurable_subtype_coe (measurableSet_Icc.prod measurableSet_Icc).compl]
      have hsub : (Subtype.val : ↥(staircaseR T_log) → ℝ × ℝ) ⁻¹' (Icc aL (aL + 2) ×ˢ Icc aR (aR + 2))ᶜ ⊆
          ((Subtype.val : ↥(staircaseR T_log) → ℝ × ℝ) ⁻¹' spinClosedCell h pq)ᶜ :=
        fun x hx hC => hx (hcell_sub_sq hC)
      exact measure_mono_null hsub (ext.hsupp pq hpq)
    have hmom : ∀ P Q : ℝ[X], P.degree ≤ M → Q.degree ≤ M →
        ∫ p, P.eval p.1 * Q.eval p.2 ∂(σ_R pq) =
          ∫ p, P.eval p.1 * Q.eval p.2 ∂((ext.μ_cell pq).map Subtype.val) := fun P Q hP hQ => by
      simp only [σ_R, hpq, ↓reduceDIte]
      exact hmom_i pq hpq P Q hP hQ
    have haL0 : 0 ≤ aL := le_min (mul_nonneg (Nat.cast_nonneg _) hh0.le) (by linarith only [hR2])
    have haLR : aL + 2 ≤ R := by linarith only [min_le_right ((pq.1 : ℝ) * h) (R - 2)]
    have haR0 : 0 ≤ aR := le_min (mul_nonneg (Nat.cast_nonneg _) hh0.le) (by linarith only [hR2])
    have haRR : aR + 2 ≤ R := by linarith only [min_le_right ((pq.2 : ℝ) * h) (R - 2)]
    obtain ⟨ϱ, hc, hcross, hbd⟩ := cos2d_repair hR0 M haL0 haLR haR0 haRR hσ_supp hμ_supp hmom
    refine ⟨ϱ, hc, hcross, fun {r} h0 h1 h2 => ?_⟩
    have hb : |ϱ r| ≤ 12 * ((σ_R pq).real univ + ((ext.μ_cell pq).map Subtype.val).real univ) *
        (min (1 : ℝ) ((2 * π * Real.exp 1 * r.1 / ((M + 1 : ℕ) : ℝ)) ^ (M + 1)) +
         min (1 : ℝ) ((2 * π * Real.exp 1 * r.2 / ((M + 1 : ℕ) : ℝ)) ^ (M + 1))) +
      96 * R ^ 2 * max 2 (256 * π ^ 2 * R ^ 4 * Real.exp (8 * π * R ^ 2)) *
        ((σ_R pq).real univ + ((ext.μ_cell pq).map Subtype.val).real univ) *
        (2 * π * Real.exp 1 * R / ((M + 1 : ℕ) : ℝ)) ^ (M + 1) := hbd h0 h1 h2
    have hcast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hb
    exact hb
  choose ϱ_pq hϱ_cont hϱ_cross hϱ_bd using hrepair_all
  let ϱ_tot : ℝ × ℝ → ℝ := fun r =>
    ∑ pq ∈ spinShellCells T_log j, if hpq : pq ∈ spinShellCells T_log j then ϱ_pq pq hpq r else 0
  have hϱ_tot_cont : Continuous ϱ_tot := by
    refine continuous_finsetSum _ fun pq _ => ?_
    by_cases hpq : pq ∈ spinShellCells T_log j
    · simp only [hpq, ↓reduceDIte]; exact hϱ_cont pq hpq
    · simp only [hpq, ↓reduceDIte]; exact continuous_const
  let TailR : Set (ℝ × ℝ) := Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) \ cos2DBandSet R
  have hmTailR : MeasurableSet TailR :=
    (measurableSet_Ici.prod measurableSet_Ici).diff (measurableSet_cos2DBandSet R)
  have hTailR_sub : TailR ⊆ staircaseR T_log := fun r hr => by
    refine staircaseR_tail_subset hT0 ⟨hr.1, ?_⟩
    rw [mem_prod, mem_Iio, mem_Iio, not_and_or, not_lt, not_lt]
    have hnot := hr.2
    unfold cos2DBandSet at hnot
    rw [mem_prod, mem_Icc, mem_Icc, not_and_or] at hnot
    have hRstar_le : (spinRStar T_log : ℝ) ≤ R := by
      have : (spinRStar T_log : ℝ) + 1 ≤ R := le_max_left _ _
      linarith
    rcases hnot with h1 | h2
    · rw [not_and_or] at h1
      rcases h1 with h1 | h1
      · exact absurd hr.1.1 h1
      · left; linarith [not_le.mp h1]
    · rw [not_and_or] at h2
      rcases h2 with h2 | h2
      · exact absurd hr.1.2 h2
      · right; linarith [not_le.mp h2]
  let RpR : Measure (ℝ × ℝ) := (volume.restrict TailR).withDensity fun r => ENNReal.ofReal (max (ϱ_tot r) 0)
  let RmR : Measure (ℝ × ℝ) := (volume.restrict TailR).withDensity fun r => ENNReal.ofReal (max (-ϱ_tot r) 0)
  let Rp : Measure ↥(staircaseR T_log) := RpR.comap Subtype.val
  let Rm : Measure ↥(staircaseR T_log) := RmR.comap Subtype.val
  have hRpR_compl : RpR (staircaseR T_log)ᶜ = 0 := by
    dsimp [RpR]
    rw [withDensity_apply _ hcX.measurableSet.compl, Measure.restrict_restrict hcX.measurableSet.compl]
    have hemp : (staircaseR T_log)ᶜ ∩ TailR = ∅ := by
      ext r; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
      exact fun h1 h2 => h1 (hTailR_sub h2)
    rw [hemp, Measure.restrict_empty, lintegral_zero_measure]
  have hRmR_compl : RmR (staircaseR T_log)ᶜ = 0 := by
    dsimp [RmR]
    rw [withDensity_apply _ hcX.measurableSet.compl, Measure.restrict_restrict hcX.measurableSet.compl]
    have hemp : (staircaseR T_log)ᶜ ∩ TailR = ∅ := by
      ext r; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
      exact fun h1 h2 => h1 (hTailR_sub h2)
    rw [hemp, Measure.restrict_empty, lintegral_zero_measure]
  have hRp_map : Rp.map Subtype.val = RpR := by
    dsimp [Rp]
    rw [hembX.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem
      (measure_eq_zero_iff_ae_notMem.1 hRpR_compl |>.mono fun _ hx => not_not.mp hx)
  have hRm_map : Rm.map Subtype.val = RmR := by
    dsimp [Rm]
    rw [hembX.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem
      (measure_eq_zero_iff_ae_notMem.1 hRmR_compl |>.mono fun _ hx => not_not.mp hx)
  have hmass_tot : ∑ pq ∈ spinShellCells T_log j,
      ((σ_R pq).real univ + ((ext.μ_cell pq).map Subtype.val).real univ) ≤
      27 * R * Real.exp (6 * π * a + 4 * π * Real.sqrt a * R) := by
    have hσ_eq_μ : ∀ pq ∈ spinShellCells T_log j,
        (σ_R pq).real univ = ((ext.μ_cell pq).map Subtype.val).real univ := fun pq hpq => by
      have h0 := hmom_i pq hpq 1 1 (by simp) (by simp)
      simp only [Polynomial.eval_one, one_mul, integral_const, smul_eq_mul, mul_one] at h0
      simpa [σ_R, hpq] using h0
    have hsum_σμ : ∑ pq ∈ spinShellCells T_log j,
        ((σ_R pq).real univ + ((ext.μ_cell pq).map Subtype.val).real univ) =
        2 * μ_sum.real (Subtype.val ⁻¹' (Icc 0 R ×ˢ Icc 0 R)) := by
      have hsum_μ : ∑ pq ∈ spinShellCells T_log j, ((ext.μ_cell pq).map Subtype.val).real univ =
          μ_sum.real (Subtype.val ⁻¹' (Icc 0 R ×ˢ Icc 0 R)) := by
        have hbox_eq : ∀ pq ∈ spinShellCells T_log j,
            (ext.μ_cell pq).real (Subtype.val ⁻¹' (Icc 0 R ×ˢ Icc 0 R)) =
              ((ext.μ_cell pq).map Subtype.val).real univ := fun pq hpq => by
          have hsub : (Subtype.val : ↥(staircaseR T_log) → ℝ × ℝ) ⁻¹' spinClosedCell h pq ⊆
              (Subtype.val : ↥(staircaseR T_log) → ℝ × ℝ) ⁻¹' (Icc 0 R ×ˢ Icc 0 R) :=
            Set.preimage_mono (hclosed_box_R pq hpq)
          have hc0 : (ext.μ_cell pq) (Subtype.val ⁻¹' (Icc 0 R ×ˢ Icc 0 R))ᶜ = 0 :=
            measure_mono_null (compl_subset_compl.mpr hsub) (ext.hsupp pq hpq)
          have hμu : (ext.μ_cell pq) (Subtype.val ⁻¹' (Icc 0 R ×ˢ Icc 0 R)) = (ext.μ_cell pq) univ := by
            have hmeas_pre : MeasurableSet ((Subtype.val : ↥(staircaseR T_log) → ℝ × ℝ) ⁻¹'
                (Icc (0 : ℝ) R ×ˢ Icc (0 : ℝ) R)) :=
              (measurableSet_Icc.prod measurableSet_Icc).preimage measurable_subtype_coe
            have := measure_add_measure_compl (μ := ext.μ_cell pq) hmeas_pre
            rw [hc0, add_zero] at this; exact this
          rw [measureReal_def, measureReal_def, hμu,
            Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ]
        rw [← Finset.sum_congr rfl hbox_eq]
        dsimp [μ_sum]
        rw [Measure.real, spin_finset_sum_measure_apply]
        have hfin_set : ∀ pq ∈ spinShellCells T_log j,
            (ext.μ_cell pq) (Subtype.val ⁻¹' (Icc 0 R ×ˢ Icc 0 R)) ≠ ⊤ := fun pq hpq =>
          @measure_ne_top _ _ _ (ext.hfin pq hpq) _
        rw [ENNReal.toReal_sum hfin_set]
        rfl
      calc ∑ pq ∈ spinShellCells T_log j,
              ((σ_R pq).real univ + ((ext.μ_cell pq).map Subtype.val).real univ)
          = ∑ pq ∈ spinShellCells T_log j,
              (2 * ((ext.μ_cell pq).map Subtype.val).real univ) := by
            refine Finset.sum_congr rfl fun pq hpq => ?_
            rw [hσ_eq_μ pq hpq]; ring
        _ = 2 * ∑ pq ∈ spinShellCells T_log j, ((ext.μ_cell pq).map Subtype.val).real univ :=
            (Finset.mul_sum _ _ _).symm
        _ = 2 * μ_sum.real (Subtype.val ⁻¹' (Icc 0 R ×ˢ Icc 0 R)) := by rw [hsum_μ]
    have hμ_le_nu0 : μ_sum (Subtype.val ⁻¹' (Icc 0 R ×ˢ Icc 0 R)) ≤
        ENNReal.ofReal (9 / 8 : ℝ) * S.ν0 (Subtype.val ⁻¹' (Icc 0 R ×ˢ Icc 0 R)) := by
      calc μ_sum (Subtype.val ⁻¹' (Icc 0 R ×ˢ Icc 0 R))
          ≤ lam (Subtype.val ⁻¹' (Icc 0 R ×ˢ Icc 0 R)) := Measure.le_iff'.1 ext.hmu_le _
        _ ≤ (ENNReal.ofReal (9 / 8 : ℝ) • S.ν0) (Subtype.val ⁻¹' (Icc 0 R ×ˢ Icc 0 R)) :=
            S.lam_le_nu0 hinv _
        _ = ENNReal.ofReal (9 / 8 : ℝ) * S.ν0 (Subtype.val ⁻¹' (Icc 0 R ×ˢ Icc 0 R)) := rfl
    have hnu0_le_count : S.ν0 (Subtype.val ⁻¹' (Icc 0 R ×ˢ Icc 0 R)) ≤
        ν₀.ν (spinSquareMap '' (Icc 0 R ×ˢ Icc 0 R)) := by
      have hκ_le : ENNReal.ofReal κ ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hκ1
      have h1 : S.ν0 (Subtype.val ⁻¹' (Icc 0 R ×ˢ Icc 0 R)) ≤
          (ν₀.ν.map spinSqrtMap) (Icc 0 R ×ˢ Icc 0 R) := by
        dsimp [S, spinShellSetup]
        rw [smul_apply, smul_eq_mul, hembX.comap_apply]
        calc ENNReal.ofReal κ * (ν₀.ν.map spinSqrtMap) (Subtype.val '' (Subtype.val ⁻¹' (Icc 0 R ×ˢ Icc 0 R)))
            ≤ 1 * (ν₀.ν.map spinSqrtMap) (Subtype.val '' (Subtype.val ⁻¹' (Icc 0 R ×ˢ Icc 0 R))) :=
              mul_le_mul' hκ_le le_rfl
          _ = (ν₀.ν.map spinSqrtMap) (Subtype.val '' (Subtype.val ⁻¹' (Icc 0 R ×ˢ Icc 0 R))) := one_mul _
          _ ≤ (ν₀.ν.map spinSqrtMap) (Icc 0 R ×ˢ Icc 0 R) :=
              measure_mono (Set.image_preimage_subset _ _)
      have h2 : (ν₀.ν.map spinSqrtMap) (Icc 0 R ×ˢ Icc 0 R) ≤
          ν₀.ν (spinSquareMap '' (Icc 0 R ×ˢ Icc 0 R)) := by
        rw [Measure.map_apply measurable_spinSqrtMap (measurableSet_Icc.prod measurableSet_Icc)]
        have hsub : spinSqrtMap ⁻¹' (Icc 0 R ×ˢ Icc 0 R) ⊆
            (staircaseT T_log)ᶜ ∪ (spinSquareMap '' (Icc 0 R ×ˢ Icc 0 R)) := by
          intro t ht
          by_cases htX : t ∈ staircaseT T_log
          · right
            have htl := staircaseT_subset_liouvilleCone hT1 htX
            exact ⟨spinSqrtMap t, ht, spinSquareMap_spinSqrtMap htl.1 htl.2.1⟩
          · exact Or.inl htX
        calc ν₀.ν (spinSqrtMap ⁻¹' (Icc 0 R ×ˢ Icc 0 R))
            ≤ ν₀.ν ((staircaseT T_log)ᶜ ∪ (spinSquareMap '' (Icc 0 R ×ˢ Icc 0 R))) :=
              measure_mono hsub
          _ ≤ ν₀.ν (staircaseT T_log)ᶜ + ν₀.ν (spinSquareMap '' (Icc 0 R ×ˢ Icc 0 R)) :=
              measure_union_le _ _
          _ = ν₀.ν (spinSquareMap '' (Icc 0 R ×ˢ Icc 0 R)) := by rw [ν₀.supp, zero_add]
      exact h1.trans h2
    have hμ_count_real : μ_sum.real (Subtype.val ⁻¹' (Icc 0 R ×ˢ Icc 0 R)) ≤
        (9 / 8 : ℝ) * (12 * R * Real.exp (6 * π * a + 4 * π * Real.sqrt a * R)) := by
      have hc_img : IsCompact (spinSquareMap '' (Icc 0 R ×ˢ Icc 0 R)) :=
        (isCompact_Icc.prod isCompact_Icc).image continuous_spinSquareMap
      have hfin_img : ν₀.ν (spinSquareMap '' (Icc 0 R ×ˢ Icc 0 R)) ≠ ⊤ := by
        have hlap := ν₀.finite_laplace one_pos
        have hbd : ENNReal.ofReal (Real.exp (-2 * π * (R ^ 2 / 2 + R ^ 2 / 2))) *
            ν₀.ν (spinSquareMap '' (Icc 0 R ×ˢ Icc 0 R)) ≤
            ∫⁻ p, ‖Real.exp (-2 * π * 1 * (p.1 + p.2))‖ₑ ∂ν₀.ν := by
          calc ENNReal.ofReal (Real.exp (-2 * π * (R ^ 2 / 2 + R ^ 2 / 2))) *
                  ν₀.ν (spinSquareMap '' (Icc 0 R ×ˢ Icc 0 R))
              = ∫⁻ _ in (spinSquareMap '' (Icc 0 R ×ˢ Icc 0 R)),
                  ENNReal.ofReal (Real.exp (-2 * π * (R ^ 2 / 2 + R ^ 2 / 2))) ∂ν₀.ν :=
                (setLIntegral_const _ _).symm
            _ ≤ ∫⁻ p in (spinSquareMap '' (Icc 0 R ×ˢ Icc 0 R)),
                  ‖Real.exp (-2 * π * 1 * (p.1 + p.2))‖ₑ ∂ν₀.ν := by
                refine setLIntegral_mono' hc_img.measurableSet ?_
                rintro _ ⟨r, hr, rfl⟩
                rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.exp_pos _).le]
                refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
                have h1 : r.1 ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr.1.1 hr.1.2 2
                have h2 : r.2 ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr.2.1 hr.2.2 2
                change -2 * π * (R ^ 2 / 2 + R ^ 2 / 2) ≤ -2 * π * 1 * (r.1 ^ 2 / 2 + r.2 ^ 2 / 2)
                nlinarith [Real.pi_pos]
            _ ≤ ∫⁻ p, ‖Real.exp (-2 * π * 1 * (p.1 + p.2))‖ₑ ∂ν₀.ν := setLIntegral_le_lintegral _ _
        by_contra htop
        have hlt := lt_of_le_of_lt hbd hlap.hasFiniteIntegral
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'] at hlt
        exact lt_irrefl ⊤ hlt
      have hcomp_real : μ_sum.real (Subtype.val ⁻¹' (Icc 0 R ×ˢ Icc 0 R)) ≤
          (9 / 8 : ℝ) * ν₀.ν.real (spinSquareMap '' (Icc 0 R ×ˢ Icc 0 R)) := by
        have hle := hμ_le_nu0.trans (mul_le_mul' le_rfl hnu0_le_count)
        have hfin98 : ENNReal.ofReal (9 / 8 : ℝ) * ν₀.ν (spinSquareMap '' (Icc 0 R ×ˢ Icc 0 R)) ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_img
        have htoReal := (ENNReal.toReal_le_toReal
          (@measure_ne_top _ _ _ hμ_fin _) hfin98).mpr hle
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at htoReal
        exact htoReal
      have hX_sub : staircaseT T_log ⊆ spinConeB 0 ∩ {p : ℝ × ℝ | 1 ≤ p.1 + p.2} := by
        intro p hp
        have htl := staircaseT_subset_liouvilleCone hT1 hp
        exact ⟨⟨by linarith only [htl.1], by linarith only [htl.2.1]⟩,
          (by linarith only [hT32] : (1 : ℝ) ≤ T_log - 1 / 2).trans htl.2.2⟩
      have h2d := spin_2d_counting_bound ha2 (le_refl (1 : ℝ)) (by linarith only [hR2] : 1 ≤ R) hX_sub ν₀
      linarith [hcomp_real, h2d]
    linarith [hsum_σμ, hμ_count_real]
  have hR_le : Rp + Rm ≤ S.cm ((1 / 2 : ℝ) ^ (j + 4)) := by
    have hpt_tot : ∀ r ∈ TailR, |ϱ_tot r| ≤ (1 / 2 : ℝ) ^ (j + 4) * S.δ * spinW18 a r := fun r hr => by
      have hnot : r ∉ cos2DBandSet R := hr.2
      have hb := spin_repair_density_bound ha0 hκ0 hM1 hR0.le hInt_asymp hDir_asymp
        (spinShellCells T_log j)
        (fun pq r => if hpq : pq ∈ spinShellCells T_log j then ϱ_pq pq hpq r else 0)
        (fun pq => (σ_R pq).real univ + ((ext.μ_cell pq).map Subtype.val).real univ)
        (fun _ _ => add_nonneg measureReal_nonneg measureReal_nonneg)
        hmass_tot
        (fun pq hpq r hr1 hr2 hro => by
          simp only [hpq, ↓reduceDIte]
          exact hϱ_bd pq hpq hr1 hr2 hro)
        hr.1.1 hr.1.2 hnot
      exact hb
    refine Measure.le_iff.2 fun A hA => ?_
    rw [add_apply]
    dsimp [Rp, Rm]
    rw [hembX.comap_apply, hembX.comap_apply]
    have hsub_A : Subtype.val '' A ⊆ staircaseR T_log := fun y hy => by
      obtain ⟨x, _, rfl⟩ := hy
      exact x.2
    have hmA_R : MeasurableSet (Subtype.val '' A) := hembX.measurableSet_image.mpr hA
    have hsum_R : RpR (Subtype.val '' A) + RmR (Subtype.val '' A) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 4) * S.δ) * rhoStairR a T_log (Subtype.val '' A) := by
      dsimp [RpR, RmR]
      have hmeasP : Measurable (fun r : ℝ × ℝ => ENNReal.ofReal (max (ϱ_tot r) 0)) :=
        ENNReal.measurable_ofReal.comp (hϱ_tot_cont.max continuous_const).measurable
      rw [withDensity_apply _ hmA_R, withDensity_apply _ hmA_R,
        ← lintegral_add_left hmeasP,
        rhoStairR, withDensity_apply _ hmA_R,
        ← lintegral_const_mul _ (by unfold spinW18; fun_prop : Measurable fun r => ENNReal.ofReal (spinW18 a r))]
      rw [Measure.restrict_restrict hmA_R, Measure.restrict_restrict hmA_R]
      have hsplit : ∫⁻ r in (Subtype.val '' A) ∩ TailR,
            (ENNReal.ofReal (max (ϱ_tot r) 0) + ENNReal.ofReal (max (-ϱ_tot r) 0)) ∂volume ≤
          ∫⁻ r in (Subtype.val '' A) ∩ staircaseR T_log,
            ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 4) * S.δ) * ENNReal.ofReal (spinW18 a r) ∂volume := by
        calc ∫⁻ r in (Subtype.val '' A) ∩ TailR,
                (ENNReal.ofReal (max (ϱ_tot r) 0) + ENNReal.ofReal (max (-ϱ_tot r) 0)) ∂volume
            ≤ ∫⁻ r in (Subtype.val '' A) ∩ TailR,
                ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 4) * S.δ) * ENNReal.ofReal (spinW18 a r) ∂volume := by
              refine setLIntegral_mono' (hmA_R.inter hmTailR) fun r ⟨_, hrT⟩ => ?_
              rw [← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
                ← ENNReal.ofReal_mul (by have := S.δ_pos; positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hmax_eq : max (ϱ_tot r) 0 + max (-ϱ_tot r) 0 = |ϱ_tot r| := by
                rcases le_total (ϱ_tot r) 0 with h0 | h0
                · simp [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), abs_of_nonpos h0]
                · simp [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), abs_of_nonneg h0]
              rw [hmax_eq]
              exact hpt_tot r hrT
          _ ≤ ∫⁻ r in (Subtype.val '' A) ∩ staircaseR T_log,
                ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 4) * S.δ) * ENNReal.ofReal (spinW18 a r) ∂volume :=
              lintegral_mono_set (Set.inter_subset_inter_right _ hTailR_sub)
      exact hsplit
    calc RpR (Subtype.val '' A) + RmR (Subtype.val '' A)
        ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 4) * S.δ) * rhoStairR a T_log (Subtype.val '' A) := hsum_R
      _ = S.cm ((1 / 2 : ℝ) ^ (j + 4)) A := by
          simp only [ShellSetup.cm, S, spinShellSetup, smul_apply, smul_eq_mul, hembX.comap_apply]
  have hRp_null : Rp (S.Ω (j + 2)) = 0 := by
    dsimp [Rp]
    rw [hembX.comap_apply, spinΩ_eq (ha4096.trans ha) hT1 hκ_pos hκ1 ν₀ hres (j + 2)]
    dsimp [RpR]
    have hm_img : MeasurableSet (Subtype.val '' (Subtype.val ⁻¹'
        (Iio (spinShellR T_log (j + 2)) ×ˢ Iio (spinShellR T_log (j + 2))) :
        Set ↥(staircaseR T_log))) :=
      hembX.measurableSet_image.mpr ((measurableSet_Iio.prod measurableSet_Iio).preimage measurable_subtype_coe)
    rw [withDensity_apply _ hm_img, Measure.restrict_restrict hm_img]
    have hemp : (Subtype.val '' (Subtype.val ⁻¹'
        (Iio (spinShellR T_log (j + 2)) ×ˢ Iio (spinShellR T_log (j + 2))) :
        Set ↥(staircaseR T_log))) ∩ TailR = ∅ := by
      ext r; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨x, hx, rfl⟩ hrT
      apply hrT.2
      have h1 : 0 ≤ x.1.1 := hrT.1.1
      have h2 : 0 ≤ x.1.2 := hrT.1.2
      exact ⟨⟨h1, hx.1.le.trans hrj2_le_R⟩, ⟨h2, hx.2.le.trans hrj2_le_R⟩⟩
    rw [hemp, Measure.restrict_empty, lintegral_zero_measure]
  have hRm_null : Rm (S.Ω (j + 2)) = 0 := by
    dsimp [Rm]
    rw [hembX.comap_apply, spinΩ_eq (ha4096.trans ha) hT1 hκ_pos hκ1 ν₀ hres (j + 2)]
    dsimp [RmR]
    have hm_img : MeasurableSet (Subtype.val '' (Subtype.val ⁻¹'
        (Iio (spinShellR T_log (j + 2)) ×ˢ Iio (spinShellR T_log (j + 2))) :
        Set ↥(staircaseR T_log))) :=
      hembX.measurableSet_image.mpr ((measurableSet_Iio.prod measurableSet_Iio).preimage measurable_subtype_coe)
    rw [withDensity_apply _ hm_img, Measure.restrict_restrict hm_img]
    have hemp : (Subtype.val '' (Subtype.val ⁻¹'
        (Iio (spinShellR T_log (j + 2)) ×ˢ Iio (spinShellR T_log (j + 2))) :
        Set ↥(staircaseR T_log))) ∩ TailR = ∅ := by
      ext r; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨x, hx, rfl⟩ hrT
      apply hrT.2
      have h1 : 0 ≤ x.1.1 := hrT.1.1
      have h2 : 0 ≤ x.1.2 := hrT.1.2
      exact ⟨⟨h1, hx.1.le.trans hrj2_le_R⟩, ⟨h2, hx.2.le.trans hrj2_le_R⟩⟩
    rw [hemp, Measure.restrict_empty, lintegral_zero_measure]
  have hRp_int_K : ∀ α : S.I, Integrable (S.K α) Rp := fun α =>
    S.integrable_K (fun γ => (S.ρ_int γ).smul_measure ENNReal.ofReal_ne_top |>.mono_measure
      (hR_le.trans' (Measure.le_iff.2 fun A _ => by rw [add_apply]; exact le_self_add))) α
  have hRm_int_K : ∀ α : S.I, Integrable (S.K α) Rm := fun α =>
    S.integrable_K (fun γ => (S.ρ_int γ).smul_measure ENNReal.ofReal_ne_top |>.mono_measure
      (hR_le.trans' (Measure.le_iff.2 fun A _ => by rw [add_apply]; exact le_add_self))) α
  have hbal : ∀ α : S.I, ∫ x, S.K α x ∂σ_sum + ∫ x, S.K α x ∂Rp =
      ∫ x, S.K α x ∂μ_sum + ∫ x, S.K α x ∂Rm := fun α => by
    have hcK : Continuous (fun r : ℝ × ℝ => spinThermalX α.1.1 α.1.2 (r.1 ^ 2 / 2) (r.2 ^ 2 / 2)) := by
      unfold spinThermalX; fun_prop
    have hσ_cell_int : ∀ pq ∈ spinShellCells T_log j, Integrable (S.K α) (σ_cell pq) := fun pq hpq => by
      have hat : ShellSetup.IsIntAtomicOn (closure (S.Ω (j + 2)) \ S.Ω j) (σ_cell pq) := by
        simp only [σ_cell, hpq, ↓reduceDIte]
        exact ⟨κ_i pq hpq, fκ_i pq hpq, pts_i pq hpq, d_i pq hpq,
          fun i => ⟨(hpts_i pq hpq i).1, (hpts_i pq hpq i).2.1⟩, rfl⟩
      exact hat.integrable (S.K_cont α)
    have hμ_cell_int : ∀ pq ∈ spinShellCells T_log j, Integrable (S.K α) (ext.μ_cell pq) := fun pq hpq => by
      haveI := ext.hfin pq hpq
      have hc0 : ContinuousOn (fun r : ℝ × ℝ => spinThermalX α.1.1 α.1.2 (r.1 ^ 2 / 2) (r.2 ^ 2 / 2))
          (spinClosedCell h pq) := hcK.continuousOn
      have hsupR : ((ext.μ_cell pq).map Subtype.val) (spinClosedCell h pq)ᶜ = 0 := by
        rw [Measure.map_apply measurable_subtype_coe (measurableSet_spinClosedCell h pq).compl]
        exact ext.hsupp pq hpq
      have hintR : Integrable (fun r : ℝ × ℝ => spinThermalX α.1.1 α.1.2 (r.1 ^ 2 / 2) (r.2 ^ 2 / 2))
          ((ext.μ_cell pq).map Subtype.val) := by
        rw [← Measure.restrict_eq_self_of_ae_mem
          (measure_eq_zero_iff_ae_notMem.1 hsupR |>.mono fun _ hx => not_not.mp hx)]
        exact hc0.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      exact (integrable_map_measure hcK.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp hintR
    have hσ_eq : ∫ x, S.K α x ∂σ_sum =
        ∑ pq ∈ spinShellCells T_log j,
          ∫ p : ℝ × ℝ, spinThermalX α.1.1 α.1.2 (p.1 ^ 2 / 2) (p.2 ^ 2 / 2) ∂(σ_R pq) := by
      dsimp [σ_sum]
      rw [integral_finsetSum_measure hσ_cell_int]
      refine Finset.sum_congr rfl fun pq hpq => ?_
      have hmap_eq : (σ_cell pq).map Subtype.val = σ_R pq := by
        simp only [σ_cell, σ_R, hpq, ↓reduceDIte]
        ext A hA
        rw [Measure.map_apply measurable_subtype_coe hA,
          spin_finset_sum_measure_apply, spin_finset_sum_measure_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hA.preimage measurable_subtype_coe),
          Measure.dirac_apply' _ hA, Set.indicator_apply]
      rw [← hmap_eq, integral_map measurable_subtype_coe.aemeasurable hcK.aestronglyMeasurable]
      rfl
    have hμ_eq : ∫ x, S.K α x ∂μ_sum =
        ∑ pq ∈ spinShellCells T_log j,
          ∫ p : ℝ × ℝ, spinThermalX α.1.1 α.1.2 (p.1 ^ 2 / 2) (p.2 ^ 2 / 2)
            ∂((ext.μ_cell pq).map Subtype.val) := by
      dsimp [μ_sum]
      rw [integral_finsetSum_measure hμ_cell_int]
      refine Finset.sum_congr rfl fun pq hpq => ?_
      rw [integral_map measurable_subtype_coe.aemeasurable hcK.aestronglyMeasurable]
      rfl
    have htail_eq : ∫ x, S.K α x ∂Rp - ∫ x, S.K α x ∂Rm =
        ∑ pq ∈ spinShellCells T_log j, ∫ r in TailR,
          spinThermalX α.1.1 α.1.2 (r.1 ^ 2 / 2) (r.2 ^ 2 / 2) *
            (if hpq : pq ∈ spinShellCells T_log j then ϱ_pq pq hpq r else 0) := by
      have hRp_val : ∫ x, S.K α x ∂Rp = ∫ r in TailR,
          spinThermalX α.1.1 α.1.2 (r.1 ^ 2 / 2) (r.2 ^ 2 / 2) * max (ϱ_tot r) 0 := by
        have h1 : ∫ x, S.K α x ∂Rp =
            ∫ r, spinThermalX α.1.1 α.1.2 (r.1 ^ 2 / 2) (r.2 ^ 2 / 2) ∂RpR := by
          rw [← hRp_map, integral_map measurable_subtype_coe.aemeasurable hcK.aestronglyMeasurable]
          rfl
        rw [h1]
        dsimp [RpR]
        rw [integral_withDensity_eq_integral_toReal_smul
          (by fun_prop : Measurable fun r => ENNReal.ofReal (max (ϱ_tot r) 0))
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        refine setIntegral_congr_fun hmTailR fun r _ => ?_
        rw [smul_eq_mul, ENNReal.toReal_ofReal (le_max_right _ _), mul_comm]
      have hRm_val : ∫ x, S.K α x ∂Rm = ∫ r in TailR,
          spinThermalX α.1.1 α.1.2 (r.1 ^ 2 / 2) (r.2 ^ 2 / 2) * max (-ϱ_tot r) 0 := by
        have h1 : ∫ x, S.K α x ∂Rm =
            ∫ r, spinThermalX α.1.1 α.1.2 (r.1 ^ 2 / 2) (r.2 ^ 2 / 2) ∂RmR := by
          rw [← hRm_map, integral_map measurable_subtype_coe.aemeasurable hcK.aestronglyMeasurable]
          rfl
        rw [h1]
        dsimp [RmR]
        rw [integral_withDensity_eq_integral_toReal_smul
          (by fun_prop : Measurable fun r => ENNReal.ofReal (max (-ϱ_tot r) 0))
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        refine setIntegral_congr_fun hmTailR fun r _ => ?_
        rw [smul_eq_mul, ENNReal.toReal_ofReal (le_max_right _ _), mul_comm]
      have hint_maxp : IntegrableOn
          (fun r : ℝ × ℝ => spinThermalX α.1.1 α.1.2 (r.1 ^ 2 / 2) (r.2 ^ 2 / 2) * max (ϱ_tot r) 0)
          TailR := by
        have h1 : Integrable (fun r => spinThermalX α.1.1 α.1.2 (r.1 ^ 2 / 2) (r.2 ^ 2 / 2)) RpR := by
          rw [← hRp_map]
          exact (integrable_map_measure hcK.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mpr
            (hRp_int_K α)
        dsimp [RpR] at h1
        rw [integrable_withDensity_iff_integrable_smul₀'
          (by fun_prop : Measurable fun r => ENNReal.ofReal (max (ϱ_tot r) 0)).aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
        refine h1.congr (Filter.Eventually.of_forall fun r => ?_)
        dsimp only
        rw [smul_eq_mul, ENNReal.toReal_ofReal (le_max_right _ _), mul_comm]
      have hint_maxm : IntegrableOn
          (fun r : ℝ × ℝ => spinThermalX α.1.1 α.1.2 (r.1 ^ 2 / 2) (r.2 ^ 2 / 2) * max (-ϱ_tot r) 0)
          TailR := by
        have h1 : Integrable (fun r => spinThermalX α.1.1 α.1.2 (r.1 ^ 2 / 2) (r.2 ^ 2 / 2)) RmR := by
          rw [← hRm_map]
          exact (integrable_map_measure hcK.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mpr
            (hRm_int_K α)
        dsimp [RmR] at h1
        rw [integrable_withDensity_iff_integrable_smul₀'
          (by fun_prop : Measurable fun r => ENNReal.ofReal (max (-ϱ_tot r) 0)).aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
        refine h1.congr (Filter.Eventually.of_forall fun r => ?_)
        dsimp only
        rw [smul_eq_mul, ENNReal.toReal_ofReal (le_max_right _ _), mul_comm]
      have hint_pq : ∀ pq ∈ spinShellCells T_log j, IntegrableOn
          (fun r : ℝ × ℝ => spinThermalX α.1.1 α.1.2 (r.1 ^ 2 / 2) (r.2 ^ 2 / 2) *
            (if hpq : pq ∈ spinShellCells T_log j then ϱ_pq pq hpq r else 0)) TailR := by
        intro pq hpq
        have hcr := hϱ_cross pq hpq α.2.1 α.2.2
        have h1 := hcr.1
        have h2 := hcr.2.1
        have hc_mul : IntegrableOn (fun r : ℝ × ℝ =>
            (Real.exp (-π * (α.1.1 * r.1 ^ 2 + α.1.2 * r.2 ^ 2)) +
              (α.1.1 * α.1.2) ^ (-(1 / 2 : ℝ)) *
                Real.exp (-π * (r.1 ^ 2 / α.1.1 + r.2 ^ 2 / α.1.2))) *
              |ϱ_pq pq hpq r|) TailR := by
          have heq : (fun r : ℝ × ℝ =>
              (Real.exp (-π * (α.1.1 * r.1 ^ 2 + α.1.2 * r.2 ^ 2)) +
                (α.1.1 * α.1.2) ^ (-(1 / 2 : ℝ)) *
                  Real.exp (-π * (r.1 ^ 2 / α.1.1 + r.2 ^ 2 / α.1.2))) * |ϱ_pq pq hpq r|) =
              fun r => (Real.exp (-π * (α.1.1 * r.1 ^ 2 + α.1.2 * r.2 ^ 2)) * |ϱ_pq pq hpq r|) +
                (α.1.1 * α.1.2) ^ (-(1 / 2 : ℝ)) *
                  (Real.exp (-π * (r.1 ^ 2 / α.1.1 + r.2 ^ 2 / α.1.2)) * |ϱ_pq pq hpq r|) := by
            ext r; ring
          rw [heq]
          exact h1.add (h2.const_mul _)
        refine hc_mul.mono' ((hcK.mul (hϱ_cont pq hpq)).aestronglyMeasurable.mono_measure
          Measure.restrict_le_self |>.congr (Eventually.of_forall fun r => by simp [hpq])) ?_
        refine Eventually.of_forall fun r => ?_
        simp only [hpq, ↓reduceDIte, Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        unfold spinThermalX
        have hexp1 : -2 * π * (α.1.1 * (r.1 ^ 2 / 2) + α.1.2 * (r.2 ^ 2 / 2)) =
            -π * (α.1.1 * r.1 ^ 2 + α.1.2 * r.2 ^ 2) := by ring
        have hexp2 : -2 * π * ((r.1 ^ 2 / 2) / α.1.1 + (r.2 ^ 2 / 2) / α.1.2) =
            -π * (r.1 ^ 2 / α.1.1 + r.2 ^ 2 / α.1.2) := by ring
        rw [hexp1, hexp2]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (Real.exp_pos _).le, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (mul_pos α.2.1 α.2.2).le _),
          abs_of_nonneg (Real.exp_pos _).le]
      rw [hRp_val, hRm_val, ← integral_sub hint_maxp hint_maxm]
      have hdiff_eq : (fun r : ℝ × ℝ =>
          spinThermalX α.1.1 α.1.2 (r.1 ^ 2 / 2) (r.2 ^ 2 / 2) * max (ϱ_tot r) 0 -
            spinThermalX α.1.1 α.1.2 (r.1 ^ 2 / 2) (r.2 ^ 2 / 2) * max (-ϱ_tot r) 0) =
          fun r : ℝ × ℝ => ∑ pq ∈ spinShellCells T_log j,
            spinThermalX α.1.1 α.1.2 (r.1 ^ 2 / 2) (r.2 ^ 2 / 2) *
              (if hpq : pq ∈ spinShellCells T_log j then ϱ_pq pq hpq r else 0) := by
        ext r
        have hsub : max (ϱ_tot r) 0 - max (-ϱ_tot r) 0 = ϱ_tot r := by
          rcases le_total (ϱ_tot r) 0 with h0 | h0
          · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0)]; ring
          · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0)]; ring
        rw [← mul_sub, hsub, Finset.mul_sum]
      rw [hdiff_eq]
      exact integral_finsetSum _ hint_pq
    have hsum_zero : (∫ x, S.K α x ∂σ_sum - ∫ x, S.K α x ∂μ_sum) +
        (∫ x, S.K α x ∂Rp - ∫ x, S.K α x ∂Rm) = 0 := by
      rw [hσ_eq, hμ_eq, htail_eq, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun pq hpq => ?_
      simp only [hpq, ↓reduceDIte]
      exact (hϱ_cross pq hpq α.2.1 α.2.2).2.2
    linarith [hsum_zero]
  have hcomp : ∀ γ : S.Γ, ∫⁻ x, ENNReal.ofReal (S.e γ x) ∂σ_sum ≤
      ENNReal.ofReal (S.C γ) * ∫⁻ x, ENNReal.ofReal (S.e (S.γ' γ) x) ∂μ_sum := fun γ => by
    dsimp [σ_sum, μ_sum]
    rw [lintegral_finsetSum_measure, lintegral_finsetSum_measure, Finset.mul_sum]
    refine Finset.sum_le_sum fun pq hpq => ?_
    simp only [σ_cell, hpq, ↓reduceDIte]
    exact hcomp_i pq hpq γ
  refine ⟨σ_sum, μ_sum, Rp, Rm, ⟨hσ_atom, ext.hmu_le, hμ_fin, ?_, ?_, ?_,
    hRp_null, hRm_null, hR_le, hbal, hcomp⟩⟩
  · have hS0 : S.shell j = Subtype.val ⁻¹' (Iio (spinShellR T_log (j + 1)) ×ˢ
        Iio (spinShellR T_log (j + 1)) \ Iio (spinShellR T_log j) ×ˢ Iio (spinShellR T_log j)) := by
      change S.Ω (j + 1) \ S.Ω j = _
      rw [spinΩ_eq _ hT1 _ _ _ _ j, spinΩ_eq _ hT1 _ _ _ _ (j + 1)]
      rfl
    have hS1 : S.shell (j + 1) = Subtype.val ⁻¹' (Iio (spinShellR T_log (j + 2)) ×ˢ
        Iio (spinShellR T_log (j + 2)) \ Iio (spinShellR T_log (j + 1)) ×ˢ Iio (spinShellR T_log (j + 1))) := by
      change S.Ω (j + 2) \ S.Ω (j + 1) = _
      rw [spinΩ_eq _ hT1 _ _ _ _ (j + 1), spinΩ_eq _ hT1 _ _ _ _ (j + 2)]
      rfl
    rw [hS0, hS1]; exact ext.hmu_supp
  · intro A hA hAs
    exact ext.hshell_vanish A hA fun x hx => by
      have hx' := hAs hx
      change x ∈ S.Ω (j + 1) \ S.Ω j at hx'
      rw [spinΩ_eq _ hT1 _ _ _ _ j, spinΩ_eq _ hT1 _ _ _ _ (j + 1)] at hx'
      exact hx'
  · intro A hA hAs
    exact ext.hshell_reserve A hA fun x hx => by
      have hx' := hAs hx
      change x ∈ S.Ω (j + 2) \ S.Ω (j + 1) at hx'
      rw [spinΩ_eq _ hT1 _ _ _ _ (j + 1), spinΩ_eq _ hT1 _ _ _ _ (j + 2)] at hx'
      exact hx'


/-! ### Axiom guards -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinShellSetup_aggStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spinShellSetup_aggStep

end FormalResearch.ModularBootstrap.Spin
