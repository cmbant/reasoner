module

public import FormalResearch.ModularBootstrap.Spin.SpinContHelpers
public import FormalResearch.ModularBootstrap.Spin.SpinContAsymp
public import FormalResearch.ModularBootstrap.Integrality.ShellInvDefs

/-!
# Continuous-spin shell-cell extraction (`int:cont-spin`, Step 2 extraction)

`CFT/modular_bootstrap/paper/integrality_spin.tex`, Proof of Theorem INT-7 (`int:cont-spin`),
Step 2 (staircase shell decomposition, borrow counts, and $2h \times 2h$ square extraction):

- Partition each shell $X \cap L_k$ ($k = j + 1 \ge 1$) into a finite disjoint union of half-open
  squares `spinCell h pq` of width $h = h_k$ with $\max(p, q) = m_0(k) \ge 1$.
- For each active cell `pq ∈ spinShellCells T_log j`, form the closed $2h \times 2h$ square
  `spinClosedCell h pq ⊆ X ∩ (closure (Ω (j + 2)) \ Ω j)` and extract `μ_cell pq` in closed
  form from the stage-`j` reserve measure `lam` using `exists_add_of_measure_le`.
- Total mass `μ_cell pq univ = N_tot pq ∈ ℤ_{≥ 1}`, uniform reserve floor on `spinClosedCell h pq`,
  `∑ μ_cell ≤ lam`, exact vanishing of `lam - ∑ μ_cell` on `S.shell j`, and residual reserve
  `μ + S.cm (5 / 8) ≤ lam` on `S.shell (j + 1)`.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin

open FormalResearch.ModularBootstrap.Integrality

/-! ### Section 1: Staircase upward-closure and half-open grid cells -/

private lemma staircaseIdx_mono {T_log : ℝ} (hT : 0 < T_log) {p q p' q' : ℕ}
    (hpq : (p, q) ∈ staircaseIdx T_log) (hp : p ≤ p') (hq : q ≤ q') :
    (p', q') ∈ staircaseIdx T_log := by
  have hh0 := (spinH0_pos hT).le
  dsimp [staircaseIdx] at hpq ⊢
  have h1 : ((p : ℝ) + 1) * spinH0 T_log ≤ ((p' : ℝ) + 1) * spinH0 T_log := by
    have : (p : ℝ) ≤ (p' : ℝ) := by exact_mod_cast hp
    gcongr
  have h2 : ((q : ℝ) + 1) * spinH0 T_log ≤ ((q' : ℝ) + 1) * spinH0 T_log := by
    have : (q : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq
    gcongr
  have hs1 : (((p : ℝ) + 1) * spinH0 T_log) ^ 2 ≤ (((p' : ℝ) + 1) * spinH0 T_log) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have hs2 : (((q : ℝ) + 1) * spinH0 T_log) ^ 2 ≤ (((q' : ℝ) + 1) * spinH0 T_log) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  linarith

lemma staircaseR_upward {T_log : ℝ} (hT : 0 < T_log) {r r' : ℝ × ℝ}
    (hr : r ∈ staircaseR T_log) (h1 : r.1 ≤ r'.1) (h2 : r.2 ≤ r'.2) :
    r' ∈ staircaseR T_log := by
  have hh0 := spinH0_pos hT
  obtain ⟨pq, hpq, hp_mem⟩ := Set.mem_iUnion₂.mp hr
  have hp1 : 0 ≤ r'.1 := le_trans (le_trans (by positivity) hp_mem.1.1) h1
  have hq1 : 0 ≤ r'.2 := le_trans (le_trans (by positivity) hp_mem.2.1) h2
  set p' : ℕ := Nat.floor (r'.1 / spinH0 T_log)
  set q' : ℕ := Nat.floor (r'.2 / spinH0 T_log)
  have hpp' : pq.1 ≤ p' := Nat.le_floor ((le_div_iff₀ hh0).mpr (hp_mem.1.1.trans h1))
  have hqq' : pq.2 ≤ q' := Nat.le_floor ((le_div_iff₀ hh0).mpr (hp_mem.2.1.trans h2))
  have hpq' : (p', q') ∈ staircaseIdx T_log := staircaseIdx_mono hT hpq hpp' hqq'
  refine Set.mem_iUnion₂.mpr ⟨(p', q'), hpq', ?_⟩
  exact ⟨⟨(le_div_iff₀ hh0).mp (Nat.floor_le (div_nonneg hp1 hh0.le)),
    ((div_lt_iff₀ hh0).mp (Nat.lt_floor_add_one _)).le⟩,
    ⟨(le_div_iff₀ hh0).mp (Nat.floor_le (div_nonneg hq1 hh0.le)),
    ((div_lt_iff₀ hh0).mp (Nat.lt_floor_add_one _)).le⟩⟩

lemma staircaseR_mem_of_Ico_inter {T_log : ℝ} (hT : 0 < T_log) {p q : ℕ}
    {r : ℝ × ℝ} (hrX : r ∈ staircaseR T_log)
    (_hr1 : (p : ℝ) * spinH0 T_log ≤ r.1) (hr1' : r.1 < ((p : ℝ) + 1) * spinH0 T_log)
    (_hr2 : (q : ℝ) * spinH0 T_log ≤ r.2) (hr2' : r.2 < ((q : ℝ) + 1) * spinH0 T_log) :
    (p, q) ∈ staircaseIdx T_log := by
  have hh0 := spinH0_pos hT
  obtain ⟨pq, hpq, hp_mem⟩ := Set.mem_iUnion₂.mp hrX
  have hp_lt : (pq.1 : ℝ) * spinH0 T_log < ((p : ℝ) + 1) * spinH0 T_log :=
    hp_mem.1.1.trans_lt hr1'
  have hq_lt : (pq.2 : ℝ) * spinH0 T_log < ((q : ℝ) + 1) * spinH0 T_log :=
    hp_mem.2.1.trans_lt hr2'
  have hp_le : pq.1 ≤ p := by
    have : (pq.1 : ℝ) < (p : ℝ) + 1 := (mul_lt_mul_iff_left₀ hh0).mp hp_lt
    have : pq.1 < p + 1 := by exact_mod_cast this
    omega
  have hq_le : pq.2 ≤ q := by
    have : (pq.2 : ℝ) < (q : ℝ) + 1 := (mul_lt_mul_iff_left₀ hh0).mp hq_lt
    have : pq.2 < q + 1 := by exact_mod_cast this
    omega
  exact staircaseIdx_mono hT hpq hp_le hq_le

/-- Half-open cell `[p h, (p+1) h) × [q h, (q+1) h)`. -/
def spinCell (h : ℝ) (pq : ℕ × ℕ) : Set (ℝ × ℝ) :=
  Ico ((pq.1 : ℝ) * h) (((pq.1 : ℝ) + 1) * h) ×ˢ
    Ico ((pq.2 : ℝ) * h) (((pq.2 : ℝ) + 1) * h)

/-- Closed `2h × 2h` cell `[p h, (p+2) h] × [q h, (q+2) h]`. -/
def spinClosedCell (h : ℝ) (pq : ℕ × ℕ) : Set (ℝ × ℝ) :=
  Icc ((pq.1 : ℝ) * h) (((pq.1 : ℝ) + 2) * h) ×ˢ
    Icc ((pq.2 : ℝ) * h) (((pq.2 : ℝ) + 2) * h)

lemma measurableSet_spinCell (h : ℝ) (pq : ℕ × ℕ) : MeasurableSet (spinCell h pq) :=
  measurableSet_Ico.prod measurableSet_Ico

lemma measurableSet_spinClosedCell (h : ℝ) (pq : ℕ × ℕ) : MeasurableSet (spinClosedCell h pq) :=
  measurableSet_Icc.prod measurableSet_Icc

lemma spinCell_pairwiseDisjoint {h : ℝ} (hh : 0 < h) :
    Set.PairwiseDisjoint (univ : Set (ℕ × ℕ)) (spinCell h) := by
  intro a _ b _ hab
  rw [Function.onFun, Set.disjoint_left]
  intro r ha hb
  apply hab; ext
  · have h1 : (a.1 : ℝ) < (b.1 : ℝ) + 1 :=
      (mul_lt_mul_iff_left₀ hh).mp (ha.1.1.trans_lt hb.1.2)
    have h2 : (b.1 : ℝ) < (a.1 : ℝ) + 1 :=
      (mul_lt_mul_iff_left₀ hh).mp (hb.1.1.trans_lt ha.1.2)
    have ha1 : a.1 < b.1 + 1 := by exact_mod_cast h1
    have hb1 : b.1 < a.1 + 1 := by exact_mod_cast h2
    omega
  · have h1 : (a.2 : ℝ) < (b.2 : ℝ) + 1 :=
      (mul_lt_mul_iff_left₀ hh).mp (ha.2.1.trans_lt hb.2.2)
    have h2 : (b.2 : ℝ) < (a.2 : ℝ) + 1 :=
      (mul_lt_mul_iff_left₀ hh).mp (hb.2.1.trans_lt ha.2.2)
    have ha2 : a.2 < b.2 + 1 := by exact_mod_cast h1
    have hb2 : b.2 < a.2 + 1 := by exact_mod_cast h2
    omega

/-- Integer coordinate index `m₀(j)` of shell `j` (`k = j + 1`):
`r_j = m₀(j) * h_{j+1}` and `r_{j+1} = (m₀(j) + 1) * h_{j+1}`. -/
noncomputable def spinShellM0 (T_log : ℝ) (j : ℕ) : ℕ :=
  if j + 1 ≤ spinK0 T_log then spinP0 T_log + j
  else spinRStar T_log + (j - spinK0 T_log)

lemma spinShellM0_pos {T_log : ℝ} (hT : 1 ≤ T_log) (j : ℕ) : 1 ≤ spinShellM0 T_log j := by
  unfold spinShellM0
  split_ifs
  · have h2 : (4 : ℝ) ≤ (spinN0 T_log : ℝ) * Real.sqrt T_log := by
      have hsqT : 1 ≤ Real.sqrt T_log := Real.one_le_sqrt.mpr hT
      have hsq2 : 1 ≤ Real.sqrt (2 * T_log) := Real.one_le_sqrt.mpr (by linarith)
      have hN : 4 * Real.sqrt (2 * T_log) ≤ (spinN0 T_log : ℝ) := Nat.le_ceil _
      calc (4 : ℝ) = (4 * 1) * 1 := by ring
        _ ≤ (4 * Real.sqrt (2 * T_log)) * Real.sqrt T_log := by gcongr
        _ ≤ (spinN0 T_log : ℝ) * Real.sqrt T_log := by gcongr
    have hfl : 4 ≤ Nat.floor ((spinN0 T_log : ℝ) * Real.sqrt T_log) := Nat.le_floor h2
    unfold spinP0; omega
  · have : 1 ≤ spinRStar T_log := by unfold spinRStar; omega
    omega

lemma spinShellR_j_eq_m0 {T_log : ℝ} (hT : 1 ≤ T_log) (j : ℕ) :
    spinShellR T_log j = (spinShellM0 T_log j : ℝ) * spinShellH T_log (j + 1) := by
  have heq := spinShellR_div_shellH hT (by omega : 1 ≤ j + 1)
  rw [Nat.add_sub_cancel] at heq
  rw [heq]; unfold spinShellM0; push_cast; rfl

lemma spinShellR_succ_eq_m0 {T_log : ℝ} (hT : 1 ≤ T_log) (j : ℕ) :
    spinShellR T_log (j + 1) =
      ((spinShellM0 T_log j : ℝ) + 1) * spinShellH T_log (j + 1) := by
  have hsub := spinShellR_sub_eq_shellH hT (by omega : 1 ≤ j + 1)
  rw [Nat.add_sub_cancel] at hsub
  have hj := spinShellR_j_eq_m0 hT j
  linarith

lemma spinShellR_step_twice_le {T_log : ℝ} (hT : 1 ≤ T_log) (j : ℕ) :
    ((spinShellM0 T_log j : ℝ) + 2) * spinShellH T_log (j + 1) ≤ spinShellR T_log (j + 2) := by
  have h1 : spinShellR T_log (j + 1) + spinShellH T_log (j + 2) ≤ spinShellR T_log (j + 2) :=
    spinShellR_step_le hT (j + 1)
  have hH_le : spinShellH T_log (j + 1) ≤ spinShellH T_log (j + 2) := by
    unfold spinShellH
    split_ifs with h1c h2c h2c
    · exact le_rfl
    · exact (spinH0_le (by linarith)).trans (by
        rw [div_le_one (by positivity)]
        have : 1 ≤ Real.sqrt (2 * T_log) := Real.one_le_sqrt.mpr (by linarith)
        linarith)
    · omega
    · exact le_rfl
  have hsucc := spinShellR_succ_eq_m0 hT j
  linarith

open scoped Classical in
/-- Active half-open shell cells in `X ∩ L_{j+1}`. -/
noncomputable def spinShellCells (T_log : ℝ) (j : ℕ) : Finset (ℕ × ℕ) :=
  let m0 := spinShellM0 T_log j
  let h := spinShellH T_log (j + 1)
  ((Finset.Icc 0 m0) ×ˢ (Finset.Icc 0 m0)).filter fun pq =>
    max pq.1 pq.2 = m0 ∧ spinCell h pq ⊆ staircaseR T_log

/-- Outer buffer cells in `L_{j+2}` of width `h_{j+1}`. -/
noncomputable def spinShellOuterCells (T_log : ℝ) (j : ℕ) : Finset (ℕ × ℕ) :=
  let m0 := spinShellM0 T_log j
  ((Finset.Icc 0 (m0 + 1)) ×ˢ (Finset.Icc 0 (m0 + 1))).filter fun pq => max pq.1 pq.2 = m0 + 1

open scoped Classical in
lemma mem_spinShellCells_iff {T_log : ℝ} {j : ℕ} {pq : ℕ × ℕ} :
    pq ∈ spinShellCells T_log j ↔
      max pq.1 pq.2 = spinShellM0 T_log j ∧
        spinCell (spinShellH T_log (j + 1)) pq ⊆ staircaseR T_log := by
  dsimp only [spinShellCells]
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨_, hmax, hsub⟩; exact ⟨hmax, hsub⟩
  · rintro ⟨hmax, hsub⟩
    exact ⟨⟨⟨Nat.zero_le _, le_trans (le_max_left _ _) hmax.le⟩,
      ⟨Nat.zero_le _, le_trans (le_max_right _ _) hmax.le⟩⟩, hmax, hsub⟩

lemma spinShellCell_inter_staircaseR_subset {T_log : ℝ} (hT : 1 ≤ T_log) (j : ℕ)
    {pq : ℕ × ℕ} (hmax : max pq.1 pq.2 = spinShellM0 T_log j)
    {r : ℝ × ℝ} (hrC : r ∈ spinCell (spinShellH T_log (j + 1)) pq) (hrX : r ∈ staircaseR T_log) :
    spinCell (spinShellH T_log (j + 1)) pq ⊆ staircaseR T_log := by
  have hT0 : 0 < T_log := by linarith
  by_cases hj : j + 1 ≤ spinK0 T_log
  · have hh : spinShellH T_log (j + 1) = spinH0 T_log := by unfold spinShellH; simp [hj]
    rw [hh] at hrC ⊢
    have hpq : pq ∈ staircaseIdx T_log :=
      staircaseR_mem_of_Ico_inter hT0 hrX hrC.1.1 hrC.1.2 hrC.2.1 hrC.2.2
    intro s hs
    exact Set.mem_iUnion₂.mpr ⟨pq, hpq, ⟨hs.1.1, hs.1.2.le⟩, ⟨hs.2.1, hs.2.2.le⟩⟩
  · have hm0 : spinShellM0 T_log j = spinRStar T_log + (j - spinK0 T_log) := by
      unfold spinShellM0; simp [hj]
    have hh : spinShellH T_log (j + 1) = 1 := by unfold spinShellH; simp [hj]
    intro s hs
    refine staircaseR_tail_subset hT0 ⟨⟨?_, ?_⟩, ?_⟩
    · exact le_trans (by positivity) hs.1.1
    · exact le_trans (by positivity) hs.2.1
    · rw [Set.mem_prod, Set.mem_Iio, Set.mem_Iio, not_and_or, not_lt, not_lt]
      rcases le_max_iff.mp (hm0 ▸ hmax).ge with hp | hq
      · left
        have hR : (spinRStar T_log : ℝ) ≤ (pq.1 : ℝ) := by exact_mod_cast (by omega : spinRStar T_log ≤ pq.1)
        exact hR.trans (by simpa [hh] using hs.1.1)
      · right
        have hR : (spinRStar T_log : ℝ) ≤ (pq.2 : ℝ) := by exact_mod_cast (by omega : spinRStar T_log ≤ pq.2)
        exact hR.trans (by simpa [hh] using hs.2.1)

lemma staircaseR_inter_shell_eq_biUnion {T_log : ℝ} (hT : 1 ≤ T_log) (j : ℕ) :
    staircaseR T_log ∩
        (Iio (spinShellR T_log (j + 1)) ×ˢ Iio (spinShellR T_log (j + 1)) \
         Iio (spinShellR T_log j) ×ˢ Iio (spinShellR T_log j)) =
      ⋃ pq ∈ spinShellCells T_log j, spinCell (spinShellH T_log (j + 1)) pq := by
  have hT0 : 0 < T_log := by linarith
  set h := spinShellH T_log (j + 1)
  set m0 := spinShellM0 T_log j
  have hhpos : 0 < h := spinShellH_pos hT0 (j + 1)
  have hrj : spinShellR T_log j = (m0 : ℝ) * h := spinShellR_j_eq_m0 hT j
  have hrj1 : spinShellR T_log (j + 1) = ((m0 : ℝ) + 1) * h := spinShellR_succ_eq_m0 hT j
  ext r
  constructor
  · rintro ⟨hrX, hr_in, hr_out⟩
    have hr_nn : 0 ≤ r.1 ∧ 0 ≤ r.2 := staircaseR_subset_quadrant hT0 hrX
    let p : ℕ := Nat.floor (r.1 / h)
    let q : ℕ := Nat.floor (r.2 / h)
    have hr1_mem : r.1 ∈ Ico ((p : ℝ) * h) (((p : ℝ) + 1) * h) :=
      ⟨(le_div_iff₀ hhpos).mp (Nat.floor_le (div_nonneg hr_nn.1 hhpos.le)),
       (div_lt_iff₀ hhpos).mp (Nat.lt_floor_add_one _)⟩
    have hr2_mem : r.2 ∈ Ico ((q : ℝ) * h) (((q : ℝ) + 1) * h) :=
      ⟨(le_div_iff₀ hhpos).mp (Nat.floor_le (div_nonneg hr_nn.2 hhpos.le)),
       (div_lt_iff₀ hhpos).mp (Nat.lt_floor_add_one _)⟩
    have hp_le : p ≤ m0 := by
      have : (p : ℝ) * h < ((m0 : ℝ) + 1) * h := hr1_mem.1.trans_lt (hrj1 ▸ hr_in.1)
      have : (p : ℝ) < (m0 : ℝ) + 1 := (mul_lt_mul_iff_left₀ hhpos).mp this
      have : p < m0 + 1 := by exact_mod_cast this
      omega
    have hq_le : q ≤ m0 := by
      have : (q : ℝ) * h < ((m0 : ℝ) + 1) * h := hr2_mem.1.trans_lt (hrj1 ▸ hr_in.2)
      have : (q : ℝ) < (m0 : ℝ) + 1 := (mul_lt_mul_iff_left₀ hhpos).mp this
      have : q < m0 + 1 := by exact_mod_cast this
      omega
    have hm0_le : m0 ≤ max p q := by
      rw [Set.mem_prod, Set.mem_Iio, Set.mem_Iio, not_and_or, not_lt, not_lt] at hr_out
      rcases hr_out with hL | hR
      · have : (m0 : ℝ) * h < ((p : ℝ) + 1) * h := (hrj ▸ hL).trans_lt hr1_mem.2
        have : m0 < p + 1 := by exact_mod_cast (mul_lt_mul_iff_left₀ hhpos).mp this
        omega
      · have : (m0 : ℝ) * h < ((q : ℝ) + 1) * h := (hrj ▸ hR).trans_lt hr2_mem.2
        have : m0 < q + 1 := by exact_mod_cast (mul_lt_mul_iff_left₀ hhpos).mp this
        omega
    have hmax : max p q = m0 := le_antisymm (max_le hp_le hq_le) hm0_le
    have hrC : r ∈ spinCell (spinShellH T_log (j + 1)) (p, q) := ⟨hr1_mem, hr2_mem⟩
    have hsub := spinShellCell_inter_staircaseR_subset hT j hmax hrC hrX
    exact Set.mem_iUnion₂.mpr ⟨(p, q), mem_spinShellCells_iff.mpr ⟨hmax, hsub⟩, hrC⟩
  · intro hU
    obtain ⟨pq, hpq, hr_mem⟩ := Set.mem_iUnion₂.mp hU
    obtain ⟨hmax, hsub⟩ := mem_spinShellCells_iff.mp hpq
    refine ⟨hsub hr_mem, ⟨?_, ?_⟩, ?_⟩
    · calc r.1 < ((pq.1 : ℝ) + 1) * h := hr_mem.1.2
        _ ≤ ((m0 : ℝ) + 1) * h := by
            gcongr; exact_mod_cast le_trans (le_max_left _ _) hmax.le
        _ = spinShellR T_log (j + 1) := hrj1.symm
    · calc r.2 < ((pq.2 : ℝ) + 1) * h := hr_mem.2.2
        _ ≤ ((m0 : ℝ) + 1) * h := by
            gcongr; exact_mod_cast le_trans (le_max_right _ _) hmax.le
        _ = spinShellR T_log (j + 1) := hrj1.symm
    · rw [Set.mem_prod, Set.mem_Iio, Set.mem_Iio, not_and_or, not_lt, not_lt]
      rcases le_max_iff.mp hmax.ge with hp | hq
      · left
        have hm : (m0 : ℝ) ≤ (pq.1 : ℝ) := by exact_mod_cast hp
        calc spinShellR T_log j = (m0 : ℝ) * h := hrj
          _ ≤ (pq.1 : ℝ) * h := by gcongr
          _ ≤ r.1 := hr_mem.1.1
      · right
        have hm : (m0 : ℝ) ≤ (pq.2 : ℝ) := by exact_mod_cast hq
        calc spinShellR T_log j = (m0 : ℝ) * h := hrj
          _ ≤ (pq.2 : ℝ) * h := by gcongr
          _ ≤ r.2 := hr_mem.2.1

lemma spinCell_succ_subset_staircaseR {T_log : ℝ} (hT : 0 < T_log) {h : ℝ} {pq : ℕ × ℕ}
    (hsub : spinCell h pq ⊆ staircaseR T_log) (hh : 0 < h) (a b : ℕ) :
    spinCell h (pq.1 + a, pq.2 + b) ⊆ staircaseR T_log := by
  intro r hr
  have hbase : ((pq.1 : ℝ) * h, (pq.2 : ℝ) * h) ∈ spinCell h pq :=
    ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
  refine staircaseR_upward hT (hsub hbase) ?_ ?_
  · have h1 : (pq.1 : ℝ) * h ≤ ((pq.1 + a : ℕ) : ℝ) * h := by push_cast; nlinarith
    exact h1.trans hr.1.1
  · have h2 : (pq.2 : ℝ) * h ≤ ((pq.2 + b : ℕ) : ℝ) * h := by push_cast; nlinarith
    exact h2.trans hr.2.1

lemma spinClosedCell_subset_staircaseR {T_log : ℝ} (hT : 0 < T_log) {h : ℝ} {pq : ℕ × ℕ}
    (hsub : spinCell h pq ⊆ staircaseR T_log) (hh : 0 < h) :
    spinClosedCell h pq ⊆ staircaseR T_log := by
  intro r hr
  have hbase : ((pq.1 : ℝ) * h, (pq.2 : ℝ) * h) ∈ spinCell h pq :=
    ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
  exact staircaseR_upward hT (hsub hbase) hr.1.1 hr.2.1

lemma spinClosedCell_closure_spec {T_log : ℝ} (hT : 1 ≤ T_log) (j : ℕ)
    {pq : ℕ × ℕ} (hpq : pq ∈ spinShellCells T_log j) :
    let h := spinShellH T_log (j + 1)
    let Ω : ℕ → Set ↥(staircaseR T_log) := fun k =>
      if k = 0 then ∅ else Subtype.val ⁻¹' (Iio (spinShellR T_log k) ×ˢ Iio (spinShellR T_log k))
    Subtype.val ⁻¹' spinClosedCell h pq ⊆ closure (Ω (j + 2)) \ Ω j := by
  have hT0 : 0 < T_log := by linarith
  intro h Ω x hx
  have hhpos : 0 < h := spinShellH_pos hT0 (j + 1)
  obtain ⟨hmax, hsub⟩ := mem_spinShellCells_iff.mp hpq
  have hrj : spinShellR T_log j = (spinShellM0 T_log j : ℝ) * h := spinShellR_j_eq_m0 hT j
  have hstep2 : ((spinShellM0 T_log j : ℝ) + 2) * h ≤ spinShellR T_log (j + 2) :=
    spinShellR_step_twice_le hT j
  have hp2_le : ((pq.1 : ℝ) + 2) * h ≤ spinShellR T_log (j + 2) := by
    have : (pq.1 : ℝ) ≤ spinShellM0 T_log j := by
      exact_mod_cast le_trans (le_max_left _ _) hmax.le
    calc ((pq.1 : ℝ) + 2) * h ≤ ((spinShellM0 T_log j : ℝ) + 2) * h := by gcongr
      _ ≤ spinShellR T_log (j + 2) := hstep2
  have hq2_le : ((pq.2 : ℝ) + 2) * h ≤ spinShellR T_log (j + 2) := by
    have : (pq.2 : ℝ) ≤ spinShellM0 T_log j := by
      exact_mod_cast le_trans (le_max_right _ _) hmax.le
    calc ((pq.2 : ℝ) + 2) * h ≤ ((spinShellM0 T_log j : ℝ) + 2) * h := by gcongr
      _ ≤ spinShellR T_log (j + 2) := hstep2
  refine ⟨?_, ?_⟩
  · rw [mem_closure_iff_seq_limit]
    let seq : ℕ → ℝ × ℝ := fun n =>
      (min x.1.1 (((pq.1 : ℝ) + 2) * h - h / ((n : ℝ) + 1)),
       min x.1.2 (((pq.2 : ℝ) + 2) * h - h / ((n : ℝ) + 1)))
    have hseq_sub : ∀ n, seq n ∈ spinClosedCell h pq := fun n => by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have hdiv : h / ((n : ℝ) + 1) ≤ h := div_le_self hhpos.le hn_ge1
      have hdiv_pos : 0 < h / ((n : ℝ) + 1) := div_pos hhpos hn1
      refine ⟨⟨le_min hx.1.1 (by linarith), (min_le_left _ _).trans hx.1.2⟩,
        ⟨le_min hx.2.1 (by linarith), (min_le_left _ _).trans hx.2.2⟩⟩
    let u : ℕ → ↥(staircaseR T_log) := fun n =>
      ⟨seq n, spinClosedCell_subset_staircaseR hT0 hsub hhpos (hseq_sub n)⟩
    refine ⟨u, fun n => ?_, ?_⟩
    · simp only [Ω, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
        mem_preimage, mem_prod, mem_Iio]
      have hdiv_pos : 0 < h / ((n : ℝ) + 1) := div_pos hhpos (by positivity)
      exact ⟨(min_le_right _ _).trans_lt (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
    · rw [tendsto_subtype_rng]
      change Tendsto seq atTop (𝓝 x.1)
      have ht1 : Tendsto (fun n : ℕ => min x.1.1 (((pq.1 : ℝ) + 2) * h - h / ((n : ℝ) + 1)))
          atTop (𝓝 (min x.1.1 (((pq.1 : ℝ) + 2) * h))) := by
        refine Tendsto.min tendsto_const_nhds ?_
        have hsubt := (tendsto_const_nhds (x := ((pq.1 : ℝ) + 2) * h)).sub
          ((tendsto_const_nhds (x := h)).div_atTop
            (Filter.tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
        simpa using hsubt
      have ht2 : Tendsto (fun n : ℕ => min x.1.2 (((pq.2 : ℝ) + 2) * h - h / ((n : ℝ) + 1)))
          atTop (𝓝 (min x.1.2 (((pq.2 : ℝ) + 2) * h))) := by
        refine Tendsto.min tendsto_const_nhds ?_
        have hsubt := (tendsto_const_nhds (x := ((pq.2 : ℝ) + 2) * h)).sub
          ((tendsto_const_nhds (x := h)).div_atTop
            (Filter.tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
        simpa using hsubt
      rw [min_eq_left hx.1.2] at ht1
      rw [min_eq_left hx.2.2] at ht2
      exact ht1.prodMk_nhds ht2
  · by_cases hj0 : j = 0
    · simp [Ω, hj0]
    · simp only [Ω, hj0, ↓reduceIte, mem_preimage, mem_prod, mem_Iio, not_and_or, not_lt]
      rcases le_max_iff.mp hmax.ge with hp | hq
      · left
        have hm : (spinShellM0 T_log j : ℝ) ≤ (pq.1 : ℝ) := by exact_mod_cast hp
        calc spinShellR T_log j = (spinShellM0 T_log j : ℝ) * h := hrj
          _ ≤ (pq.1 : ℝ) * h := by gcongr
          _ ≤ x.1.1 := hx.1.1
      · right
        have hm : (spinShellM0 T_log j : ℝ) ≤ (pq.2 : ℝ) := by exact_mod_cast hq
        calc spinShellR T_log j = (spinShellM0 T_log j : ℝ) * h := hrj
          _ ≤ (pq.2 : ℝ) * h := by gcongr
          _ ≤ x.1.2 := hx.2.1

/-! ### Section 2: Borrow counts and cell measure algebra -/

/-- Number of active shell cells `pq' ∈ spinShellCells T_log j` that borrow `1 / 16` from `pq`. -/
noncomputable def spinBorrowCount (T_log : ℝ) (j : ℕ) (pq : ℕ × ℕ) : ℕ :=
  letI := Classical.propDecidable
  (if 1 ≤ pq.1 ∧ (pq.1 - 1, pq.2) ∈ spinShellCells T_log j then 1 else 0) +
  (if 1 ≤ pq.2 ∧ (pq.1, pq.2 - 1) ∈ spinShellCells T_log j then 1 else 0)

lemma spinBorrowCount_le_two (T_log : ℝ) (j : ℕ) (pq : ℕ × ℕ) :
    spinBorrowCount T_log j pq ≤ 2 := by
  unfold spinBorrowCount
  split_ifs <;> omega

lemma spinBorrowCount_eq_sum (T_log : ℝ) (j : ℕ) (pq : ℕ × ℕ) :
    (spinBorrowCount T_log j pq : ℝ) =
      ∑ ab ∈ spinShellCells T_log j,
        ((if (ab.1 + 1, ab.2) = pq then (1 : ℝ) else 0) +
         (if (ab.1, ab.2 + 1) = pq then (1 : ℝ) else 0)) := by
  classical
  have h1 : (if 1 ≤ pq.1 ∧ (pq.1 - 1, pq.2) ∈ spinShellCells T_log j then (1 : ℝ) else 0) =
      ∑ ab ∈ spinShellCells T_log j, if (ab.1 + 1, ab.2) = pq then (1 : ℝ) else 0 := by
    by_cases hp : 1 ≤ pq.1 ∧ (pq.1 - 1, pq.2) ∈ spinShellCells T_log j
    · simp only [hp]
      have huniq : (spinShellCells T_log j).filter (fun ab => (ab.1 + 1, ab.2) = pq) =
          {(pq.1 - 1, pq.2)} := by
        ext ab; simp only [Finset.mem_filter, Finset.mem_singleton, Prod.ext_iff]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          have hab_eq : ab = (pq.1 - 1, pq.2) := Prod.ext h1 h2
          refine ⟨hab_eq ▸ hp.2, by omega, h2⟩
      rw [← Finset.sum_filter, huniq, Finset.sum_singleton]
      simp
    · simp only [hp]
      refine (Finset.sum_eq_zero fun ab hab => ?_).symm
      refine ite_eq_right_iff.mpr fun heq => False.elim <| hp ?_
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      refine ⟨by omega, ?_⟩
      rwa [show (pq.1 - 1, pq.2) = ab by ext <;> omega]
  have h2 : (if 1 ≤ pq.2 ∧ (pq.1, pq.2 - 1) ∈ spinShellCells T_log j then (1 : ℝ) else 0) =
      ∑ ab ∈ spinShellCells T_log j, if (ab.1, ab.2 + 1) = pq then (1 : ℝ) else 0 := by
    by_cases hq : 1 ≤ pq.2 ∧ (pq.1, pq.2 - 1) ∈ spinShellCells T_log j
    · simp only [hq]
      have huniq : (spinShellCells T_log j).filter (fun ab => (ab.1, ab.2 + 1) = pq) =
          {(pq.1, pq.2 - 1)} := by
        ext ab; simp only [Finset.mem_filter, Finset.mem_singleton, Prod.ext_iff]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h1, by omega⟩
        · rintro ⟨h1, h2⟩
          have hab_eq : ab = (pq.1, pq.2 - 1) := Prod.ext h1 h2
          refine ⟨hab_eq ▸ hq.2, h1, by omega⟩
      rw [← Finset.sum_filter, huniq, Finset.sum_singleton]
      simp
    · simp only [hq]
      refine (Finset.sum_eq_zero fun ab hab => ?_).symm
      refine ite_eq_right_iff.mpr fun heq => False.elim <| hq ?_
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      refine ⟨by omega, ?_⟩
      rwa [show (pq.1, pq.2 - 1) = ab by ext <;> omega]
  rw [Finset.sum_add_distrib, ← h1, ← h2]
  unfold spinBorrowCount
  push_cast
  split_ifs <;> simp

lemma outer_borrow_count_le_three {T_log : ℝ} {j : ℕ} {pq' : ℕ × ℕ}
    (hpq' : pq' ∈ spinShellOuterCells T_log j) :
    (∑ ab ∈ spinShellCells T_log j,
      ((if (ab.1 + 1, ab.2) = pq' then (1 : ℝ) else 0) +
       (if (ab.1, ab.2 + 1) = pq' then (1 : ℝ) else 0) +
       (if (ab.1 + 1, ab.2 + 1) = pq' then (2 : ℝ) else 0))) ≤ 3 := by
  classical
  dsimp only [spinShellOuterCells] at hpq'
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hpq'
  set m0 := spinShellM0 T_log j
  have hmax' : max pq'.1 pq'.2 = m0 + 1 := hpq'.2
  have h1 : ∑ ab ∈ spinShellCells T_log j,
      ((if (ab.1 + 1, ab.2) = pq' then (1 : ℝ) else 0) +
       (if (ab.1, ab.2 + 1) = pq' then (1 : ℝ) else 0)) ≤ 1 := by
    by_cases hp : pq'.1 = m0 + 1 ∧ pq'.2 ≤ m0
    · have hzero2 : ∀ ab ∈ spinShellCells T_log j, (ab.1, ab.2 + 1) ≠ pq' := by
        intro ab hab heq
        have hmax := (mem_spinShellCells_iff.mp hab).1
        have : ab.1 = m0 + 1 := (congrArg Prod.fst heq).trans hp.1
        have : ab.1 ≤ m0 := le_trans (le_max_left _ _) hmax.le
        omega
      have hs1 : ∑ ab ∈ spinShellCells T_log j, (if (ab.1 + 1, ab.2) = pq' then (1 : ℝ) else 0) ≤ 1 := by
        rw [← Finset.sum_filter]
        have hsub : (spinShellCells T_log j).filter (fun ab => (ab.1 + 1, ab.2) = pq') ⊆
            {(pq'.1 - 1, pq'.2)} := by
          intro ab hab
          simp only [Finset.mem_filter, Finset.mem_singleton, Prod.ext_iff] at hab ⊢
          exact ⟨by omega, hab.2.2⟩
        calc ∑ ab ∈ (spinShellCells T_log j).filter (fun ab => (ab.1 + 1, ab.2) = pq'), (1 : ℝ)
            ≤ ∑ _ab ∈ ({(pq'.1 - 1, pq'.2)} : Finset (ℕ × ℕ)), (1 : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => zero_le_one)
          _ = 1 := by simp
      calc ∑ ab ∈ spinShellCells T_log j,
              ((if (ab.1 + 1, ab.2) = pq' then (1 : ℝ) else 0) +
               (if (ab.1, ab.2 + 1) = pq' then (1 : ℝ) else 0))
          = ∑ ab ∈ spinShellCells T_log j, (if (ab.1 + 1, ab.2) = pq' then (1 : ℝ) else 0) +
              ∑ ab ∈ spinShellCells T_log j, (if (ab.1, ab.2 + 1) = pq' then (1 : ℝ) else 0) :=
            Finset.sum_add_distrib
        _ ≤ 1 + 0 := add_le_add hs1
            (Finset.sum_eq_zero fun ab hab => ite_eq_right_iff.mpr fun h => absurd h (hzero2 ab hab)).le
        _ = 1 := add_zero 1
    · have hzero1 : ∀ ab ∈ spinShellCells T_log j, (ab.1 + 1, ab.2) ≠ pq' := by
        intro ab hab heq
        have hmax := (mem_spinShellCells_iff.mp hab).1
        rcases Prod.mk.inj heq with ⟨h1eq, h2eq⟩
        have hle1 : ab.1 ≤ m0 := le_trans (le_max_left _ _) hmax.le
        have hle2 : ab.2 ≤ m0 := le_trans (le_max_right _ _) hmax.le
        rcases le_max_iff.mp hmax'.ge with hL | hR
        · apply hp; refine ⟨by omega, by omega⟩
        · have : pq'.2 = m0 + 1 := by omega
          omega
      have hs2 : ∑ ab ∈ spinShellCells T_log j, (if (ab.1, ab.2 + 1) = pq' then (1 : ℝ) else 0) ≤ 1 := by
        by_cases hq : 1 ≤ pq'.2
        · rw [← Finset.sum_filter]
          have hsub : (spinShellCells T_log j).filter (fun ab => (ab.1, ab.2 + 1) = pq') ⊆
              {(pq'.1, pq'.2 - 1)} := by
            intro ab hab
            simp only [Finset.mem_filter, Finset.mem_singleton, Prod.ext_iff] at hab ⊢
            exact ⟨hab.2.1, by omega⟩
          calc ∑ ab ∈ (spinShellCells T_log j).filter (fun ab => (ab.1, ab.2 + 1) = pq'), (1 : ℝ)
              ≤ ∑ _ab ∈ ({(pq'.1, pq'.2 - 1)} : Finset (ℕ × ℕ)), (1 : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => zero_le_one)
            _ = 1 := by simp
        · exact (Finset.sum_eq_zero fun ab _ => ite_eq_right_iff.mpr fun heq => by
            have := congrArg Prod.snd heq; omega).le.trans zero_le_one
      calc ∑ ab ∈ spinShellCells T_log j,
              ((if (ab.1 + 1, ab.2) = pq' then (1 : ℝ) else 0) +
               (if (ab.1, ab.2 + 1) = pq' then (1 : ℝ) else 0))
          = ∑ ab ∈ spinShellCells T_log j, (if (ab.1 + 1, ab.2) = pq' then (1 : ℝ) else 0) +
              ∑ ab ∈ spinShellCells T_log j, (if (ab.1, ab.2 + 1) = pq' then (1 : ℝ) else 0) :=
            Finset.sum_add_distrib
        _ ≤ 0 + 1 := add_le_add
            (Finset.sum_eq_zero fun ab hab => ite_eq_right_iff.mpr fun h => absurd h (hzero1 ab hab)).le hs2
        _ = 1 := zero_add 1
  have h2 : ∑ ab ∈ spinShellCells T_log j,
      (if (ab.1 + 1, ab.2 + 1) = pq' then (2 : ℝ) else 0) ≤ 2 := by
    by_cases hpos : 1 ≤ pq'.1 ∧ 1 ≤ pq'.2
    · rw [← Finset.sum_filter]
      have hsub : (spinShellCells T_log j).filter (fun ab => (ab.1 + 1, ab.2 + 1) = pq') ⊆
          {(pq'.1 - 1, pq'.2 - 1)} := by
        intro ab hab
        simp only [Finset.mem_filter, Finset.mem_singleton, Prod.ext_iff] at hab ⊢
        exact ⟨by omega, by omega⟩
      calc ∑ ab ∈ (spinShellCells T_log j).filter (fun ab => (ab.1 + 1, ab.2 + 1) = pq'), (2 : ℝ)
          ≤ ∑ _ab ∈ ({(pq'.1 - 1, pq'.2 - 1)} : Finset (ℕ × ℕ)), (2 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by norm_num)
        _ = 2 := by simp
    · exact (Finset.sum_eq_zero fun ab _ => ite_eq_right_iff.mpr fun heq => by
        have h1eq := congrArg Prod.fst heq
        have h2eq := congrArg Prod.snd heq
        omega).le.trans (by norm_num)
  calc ∑ ab ∈ spinShellCells T_log j,
          ((if (ab.1 + 1, ab.2) = pq' then (1 : ℝ) else 0) +
           (if (ab.1, ab.2 + 1) = pq' then (1 : ℝ) else 0) +
           (if (ab.1 + 1, ab.2 + 1) = pq' then (2 : ℝ) else 0))
      = ∑ ab ∈ spinShellCells T_log j,
            ((if (ab.1 + 1, ab.2) = pq' then (1 : ℝ) else 0) +
             (if (ab.1, ab.2 + 1) = pq' then (1 : ℝ) else 0)) +
          ∑ ab ∈ spinShellCells T_log j,
            (if (ab.1 + 1, ab.2 + 1) = pq' then (2 : ℝ) else 0) :=
        Finset.sum_add_distrib
    _ ≤ 1 + 2 := add_le_add h1 h2
    _ = 3 := by norm_num

lemma spinClosedCell_diff_volume_zero (h : ℝ) (pq : ℕ × ℕ) :
    volume (spinClosedCell h pq \
      (spinCell h pq ∪ spinCell h (pq.1 + 1, pq.2) ∪
       spinCell h (pq.1, pq.2 + 1) ∪ spinCell h (pq.1 + 1, pq.2 + 1))) = 0 := by
  by_cases hh : h ≤ 0
  · rcases lt_or_eq_of_le hh with hh_lt | rfl
    · have hemp : spinClosedCell h pq = ∅ := by
        ext r; simp only [spinClosedCell, Set.mem_prod, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, h2⟩, _⟩; linarith
      rw [hemp, Set.empty_sdiff, measure_empty]
    · simp only [spinClosedCell, mul_zero, Set.Icc_self]
      refine measure_mono_null Set.sdiff_subset ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  · push Not at hh
    set x_top := ((pq.1 : ℝ) + 2) * h
    set y_top := ((pq.2 : ℝ) + 2) * h
    have hsub : spinClosedCell h pq \
        (spinCell h pq ∪ spinCell h (pq.1 + 1, pq.2) ∪
         spinCell h (pq.1, pq.2 + 1) ∪ spinCell h (pq.1 + 1, pq.2 + 1)) ⊆
        (({x_top} : Set ℝ) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({y_top} : Set ℝ)) := by
      rintro ⟨x, y⟩ ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hnout⟩
      by_cases hx_top : x = x_top
      · exact Or.inl ⟨hx_top, mem_univ _⟩
      · by_cases hy_top : y = y_top
        · exact Or.inr ⟨mem_univ _, hy_top⟩
        · exfalso
          apply hnout
          have hx_lt : x < ((pq.1 : ℝ) + 2) * h := lt_of_le_of_ne hx2 hx_top
          have hy_lt : y < ((pq.2 : ℝ) + 2) * h := lt_of_le_of_ne hy2 hy_top
          have hpx : x < ((pq.1 : ℝ) + 1) * h ∨ ((pq.1 : ℝ) + 1) * h ≤ x := lt_or_ge _ _
          have hqy : y < ((pq.2 : ℝ) + 1) * h ∨ ((pq.2 : ℝ) + 1) * h ≤ y := lt_or_ge _ _
          rcases hpx with hx' | hx' <;> rcases hqy with hy' | hy'
          · exact Or.inl (Or.inl (Or.inl ⟨⟨hx1, hx'⟩, ⟨hy1, hy'⟩⟩))
          · exact Or.inl (Or.inr ⟨⟨hx1, hx'⟩, ⟨by push_cast; exact hy', by push_cast; linarith⟩⟩)
          · exact Or.inl (Or.inl (Or.inr ⟨⟨by push_cast; exact hx', by push_cast; linarith⟩, ⟨hy1, hy'⟩⟩))
          · exact Or.inr ⟨⟨by push_cast; exact hx', by push_cast; linarith⟩,
              ⟨by push_cast; exact hy', by push_cast; linarith⟩⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]


/-! ### Axiom guards -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.staircaseR_upward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.staircaseR_upward

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinCell_pairwiseDisjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spinCell_pairwiseDisjoint

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinBorrowCount_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spinBorrowCount_le_two

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinBorrowCount_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spinBorrowCount_eq_sum

/-- info: 'FormalResearch.ModularBootstrap.Spin.outer_borrow_count_le_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.outer_borrow_count_le_three

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinClosedCell_closure_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spinClosedCell_closure_spec

/-- info: 'FormalResearch.ModularBootstrap.Spin.staircaseR_inter_shell_eq_biUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.staircaseR_inter_shell_eq_biUnion

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinClosedCell_diff_volume_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spinClosedCell_diff_volume_zero

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinShellCell_inter_staircaseR_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spinShellCell_inter_staircaseR_subset

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinShellR_step_twice_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spinShellR_step_twice_le

end FormalResearch.ModularBootstrap.Spin
