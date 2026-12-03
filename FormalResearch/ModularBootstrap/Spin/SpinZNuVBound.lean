module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZNuV
public import FormalResearch.ModularBootstrap.Spin.SpinZNuVKernel
public import FormalResearch.ModularBootstrap.Spin.SpinZNuVLatticeSum
public import FormalResearch.ModularBootstrap.Spin.SpinS2xS24

/-!
# SPIN-Z Part A: the `nu_V` half of the lattice trace bound (`spinnotes:L0b`(1), `eq:L0b`)

Paper III, `spinning_integer_liouville.tex`, Lemma `spinnotes:L0b`(1) ("`nu_V` bound", lines 60–64).
For every `a ≥ 2` (in particular every `c = 12a + 1 ≥ 40`), there exists `C > 0` depending only on
`a` such that for every `Φ ∈ SpinTestClass a`:

* `Integrable (spinEvalT Φ) (nuV a)` and `Integrable (fun p => |spinEvalT Φ p|) (nuV a)`,
* `∫ p, |spinEvalT Φ p| ∂(nuV a) ≤ C * spinM2 a Φ`.

The proof follows the paper's shell decomposition (`r_{L,J} < 1` and `r_{L,J} ∈ [R, R + 1)` for
`R ≥ 1`) with the mollifier `phiR` (`SpinZNuVKernel`), `spinS24`(1) at `θ = 1 / 7`, `Da_lower`
(`SpinZVirasoroD`), and the uniform shell lattice-sum inequality `lattice_shell_tsum_le`
(`SpinZNuVLatticeSum`).
-/

@[expose] public section

open scoped Real ENNReal
open MeasureTheory Set Filter

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-! ### Elementary weight, Gaussian absorption, and series bounds -/

lemma spinV1_le_exp {a r : ℝ} (ha : 2 ≤ a) (hr : 0 ≤ r) :
    spinV1 a r ≤ Real.exp (2 * π * Real.sqrt a * r) := by
  unfold spinV1
  have hcosh_le : Real.cosh (2 * π * Real.sqrt a * r) ≤ Real.exp (2 * π * Real.sqrt a * r) := by
    rw [Real.cosh_eq]
    have hnn : 0 ≤ 2 * π * Real.sqrt a * r := by positivity
    have h1 : Real.exp (-(2 * π * Real.sqrt a * r)) ≤ Real.exp (2 * π * Real.sqrt a * r) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hcosh_pos : 0 ≤ Real.cosh (2 * π * Real.sqrt (a - 2) * r) := (Real.cosh_pos _).le
  linarith

lemma spinV1_lower_ge_half {a u : ℝ} (ha : 2 ≤ a) (hu : 1 / 2 ≤ |u|) :
    ((1 - Real.exp (-1)) ^ 2 / (8 * Real.sqrt a)) * Real.exp (2 * π * Real.sqrt a * |u|) ≤
      spinV1 a u := by
  have habs : spinV1 a u = spinV1 a |u| := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, spinV1_even]
  rw [habs, ← Da_sq_eq_spinV1 ha (abs_nonneg u)]
  have hlow := Da_lower ha (sq_nonneg |u|)
  have hsqrt : Real.sqrt (a * |u| ^ 2) = Real.sqrt a * |u| := by
    rw [Real.sqrt_mul (by linarith), Real.sqrt_sq (abs_nonneg u)]
  rw [hsqrt] at hlow
  have hmin : (1 / 4 : ℝ) ≤ min 1 (|u| ^ 2) := le_min (by norm_num) (by nlinarith)
  have he1 : 0 ≤ (1 - Real.exp (-1)) ^ 2 := sq_nonneg _
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr (by linarith)
  have hexp : 0 ≤ Real.exp (2 * π * Real.sqrt a * |u|) := (Real.exp_pos _).le
  calc ((1 - Real.exp (-1)) ^ 2 / (8 * Real.sqrt a)) * Real.exp (2 * π * Real.sqrt a * |u|)
      = (1 - Real.exp (-1)) ^ 2 / 2 * (1 / Real.sqrt a) * (1 / 4) *
          Real.exp (2 * π * (Real.sqrt a * |u|)) := by ring
    _ ≤ (1 - Real.exp (-1)) ^ 2 / 2 * (1 / Real.sqrt a) * min 1 (|u| ^ 2) *
          Real.exp (2 * π * (Real.sqrt a * |u|)) := by gcongr
    _ ≤ Da a (|u| ^ 2) := hlow

lemma gaussian_absorb {a R w : ℝ} (ha : 2 ≤ a) (hR : 1 ≤ R) :
    2 * π * Real.sqrt a * |w| - π * (R / (16 * Real.sqrt a)) * w ^ 2 ≤
      16 * π * a * Real.sqrt a := by
  have ha0 : 0 < a := by linarith
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0.le
  have h1 : π * (1 / (16 * Real.sqrt a)) * w ^ 2 ≤ π * (R / (16 * Real.sqrt a)) * w ^ 2 := by
    have : 0 ≤ π * w ^ 2 / (16 * Real.sqrt a) := by positivity
    have hmul : 1 * (π * w ^ 2 / (16 * Real.sqrt a)) ≤ R * (π * w ^ 2 / (16 * Real.sqrt a)) :=
      mul_le_mul_of_nonneg_right hR this
    linarith [show π * (1 / (16 * Real.sqrt a)) * w ^ 2 = 1 * (π * w ^ 2 / (16 * Real.sqrt a)) by ring,
      show π * (R / (16 * Real.sqrt a)) * w ^ 2 = R * (π * w ^ 2 / (16 * Real.sqrt a)) by ring]
  have h2 : 2 * π * Real.sqrt a * |w| - π * (1 / (16 * Real.sqrt a)) * w ^ 2 ≤
      16 * π * a * Real.sqrt a := by
    have heq : 16 * π * a * Real.sqrt a -
        (2 * π * Real.sqrt a * |w| - π * (1 / (16 * Real.sqrt a)) * w ^ 2) =
        (π / (16 * Real.sqrt a)) * (|w| - 16 * a) ^ 2 := by
      have hw2 : w ^ 2 = |w| ^ 2 := (sq_abs w).symm
      rw [hw2]
      field_simp [hsqa.ne']
      nlinarith [hsq]
    have hnn : 0 ≤ (π / (16 * Real.sqrt a)) * (|w| - 16 * a) ^ 2 := by positivity
    linarith
  linarith

lemma summable_sq_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    Summable (fun R : ℕ => ((R : ℝ) + 1) ^ 2 * Real.exp (-c * (R : ℝ))) := by
  have hr_pos : 0 < Real.exp (-(c / 2)) := Real.exp_pos _
  have hr_lt : Real.exp (-(c / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun R : ℕ => (16 / c ^ 2 + 2) * (Real.exp (-(c / 2))) ^ R) :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left _
  refine Summable.of_nonneg_of_le (fun R => by positivity) (fun R => ?_) hgeom
  have hexp_split : Real.exp (-c * (R : ℝ)) =
      Real.exp (-(c / 2) * (R : ℝ)) * (Real.exp (-(c / 2))) ^ R := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [hexp_split]
  have hbound : ((R : ℝ) + 1) ^ 2 * Real.exp (-(c / 2) * (R : ℝ)) ≤ 16 / c ^ 2 + 2 := by
    have ht : 0 ≤ (c / 2) * (R : ℝ) := by positivity
    have h1 : ((c / 2) * (R : ℝ)) ^ 2 / 2 ≤ Real.exp ((c / 2) * (R : ℝ)) := by
      have hsum := Real.sum_le_exp_of_nonneg ht 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum
      linarith
    have h2 : 1 ≤ Real.exp ((c / 2) * (R : ℝ)) := Real.one_le_exp ht
    have hR2 : 2 * (R : ℝ) ^ 2 = (16 / c ^ 2) * (((c / 2) * (R : ℝ)) ^ 2 / 2) := by
      field_simp [hc.ne']; ring
    have hR2' : 2 * (R : ℝ) ^ 2 ≤ (16 / c ^ 2) * Real.exp ((c / 2) * (R : ℝ)) := by
      rw [hR2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h12 : ((R : ℝ) + 1) ^ 2 ≤ 2 * (R : ℝ) ^ 2 + 2 := by
      nlinarith [sq_nonneg ((R : ℝ) - 1)]
    have hsq : ((R : ℝ) + 1) ^ 2 ≤ (16 / c ^ 2 + 2) * Real.exp ((c / 2) * (R : ℝ)) := by
      linarith
    have hexp_neg : Real.exp (-(c / 2) * (R : ℝ)) = (Real.exp ((c / 2) * (R : ℝ)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hexp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
    exact hsq
  calc ((R : ℝ) + 1) ^ 2 * (Real.exp (-(c / 2) * (R : ℝ)) * Real.exp (-(c / 2)) ^ R)
      = (((R : ℝ) + 1) ^ 2 * Real.exp (-(c / 2) * (R : ℝ))) * Real.exp (-(c / 2)) ^ R := by ring
    _ ≤ (16 / c ^ 2 + 2) * Real.exp (-(c / 2)) ^ R :=
        mul_le_mul_of_nonneg_right hbound (pow_nonneg hr_pos.le R)

lemma summable_small_uL_shell {a : ℝ} (ha : 2 ≤ a) :
    Summable (fun R : ℕ =>
      80 * (R : ℝ) * ((R : ℝ) + 1) *
        Real.exp (4 * π * Real.sqrt a * ((R : ℝ) + 1) -
          π * (R : ℝ) ^ 3 / (64 * Real.sqrt a))) := by
  have ha0 : 0 < a := by linarith
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  let R0 : ℝ := Real.sqrt (64 * Real.sqrt a * (4 * Real.sqrt a + 1 / π))
  let C0 : ℝ := Real.exp (4 * π * Real.sqrt a + (4 * π * Real.sqrt a + 1) * R0)
  have hdom : Summable (fun R : ℕ => (80 * C0) * (((R : ℝ) + 1) ^ 2 * Real.exp (-(1 : ℝ) * (R : ℝ)))) :=
    (summable_sq_mul_exp_neg (c := 1) one_pos).mul_left _
  refine Summable.of_nonneg_of_le (fun R => by positivity) (fun R => ?_) hdom
  have hR_le : (R : ℝ) * ((R : ℝ) + 1) ≤ ((R : ℝ) + 1) ^ 2 := by nlinarith
  have hexp_le : Real.exp (4 * π * Real.sqrt a * ((R : ℝ) + 1) -
      π * (R : ℝ) ^ 3 / (64 * Real.sqrt a)) ≤ C0 * Real.exp (-(1 : ℝ) * (R : ℝ)) := by
    rw [show C0 * Real.exp (-(1 : ℝ) * (R : ℝ)) =
        Real.exp (4 * π * Real.sqrt a + (4 * π * Real.sqrt a + 1) * R0 - (R : ℝ)) by
      dsimp [C0]; rw [← Real.exp_add]; congr 1; ring]
    refine Real.exp_le_exp.mpr ?_
    rcases le_or_gt (R : ℝ) R0 with hle | hgt
    · have h1 : (4 * π * Real.sqrt a + 1) * (R : ℝ) ≤ (4 * π * Real.sqrt a + 1) * R0 :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      have h2 : 0 ≤ π * (R : ℝ) ^ 3 / (64 * Real.sqrt a) := by positivity
      linarith
    · have hR0_nn : 0 ≤ R0 := Real.sqrt_nonneg _
      have hsq : R0 ^ 2 = 64 * Real.sqrt a * (4 * Real.sqrt a + 1 / π) :=
        Real.sq_sqrt (by positivity)
      have hRsq : 64 * Real.sqrt a * (4 * Real.sqrt a + 1 / π) ≤ (R : ℝ) ^ 2 := by
        rw [← hsq]; nlinarith
      have hcub : (4 * π * Real.sqrt a + 1) * (R : ℝ) ≤ π * (R : ℝ) ^ 3 / (64 * Real.sqrt a) := by
        rw [le_div_iff₀ (by positivity)]
        have hmul : (64 * Real.sqrt a * (4 * Real.sqrt a + 1 / π)) * (π * (R : ℝ)) ≤
            (R : ℝ) ^ 2 * (π * (R : ℝ)) :=
          mul_le_mul_of_nonneg_right hRsq (by positivity)
        have hlhs : (64 * Real.sqrt a * (4 * Real.sqrt a + 1 / π)) * (π * (R : ℝ)) =
            (4 * π * Real.sqrt a + 1) * (R : ℝ) * (64 * Real.sqrt a) := by
          field_simp [Real.pi_pos.ne']
        have hrhs : (R : ℝ) ^ 2 * (π * (R : ℝ)) = π * (R : ℝ) ^ 3 := by ring
        linarith
      have hnn : 0 ≤ (4 * π * Real.sqrt a + 1) * R0 := by positivity
      linarith
  calc 80 * (R : ℝ) * ((R : ℝ) + 1) *
        Real.exp (4 * π * Real.sqrt a * ((R : ℝ) + 1) - π * (R : ℝ) ^ 3 / (64 * Real.sqrt a))
      = 80 * ((R : ℝ) * ((R : ℝ) + 1)) *
        Real.exp (4 * π * Real.sqrt a * ((R : ℝ) + 1) - π * (R : ℝ) ^ 3 / (64 * Real.sqrt a)) := by ring
    _ ≤ 80 * ((R : ℝ) + 1) ^ 2 * (C0 * Real.exp (-(1 : ℝ) * (R : ℝ))) := by gcongr
    _ = 80 * C0 * (((R : ℝ) + 1) ^ 2 * Real.exp (-(1 : ℝ) * (R : ℝ))) := by ring

/-! ### Shell partition and `ENNReal.ofReal` integral helper -/

lemma tsum_nat_le_zero_add_shells (rR : ℝ) (f : ℕ → ENNReal) :
    (∑' J : ℕ, f J) ≤
      (if rLJ rR 0 < 1 then f 0 else 0) +
        ∑' R : ℕ, if 1 ≤ R then ∑ J ∈ shellFinset rR R, f J else 0 := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  let M : ℕ := Nat.floor (rLJ rR N) + 2
  have hfin : ∑ J ∈ Finset.range N, f J ≤
      (if rLJ rR 0 < 1 then f 0 else 0) +
        ∑ R ∈ Finset.range M, if 1 ≤ R then ∑ J ∈ shellFinset rR R, f J else 0 := by
    let S0 := (Finset.range N).filter fun J => rLJ rR J < 1
    let S1 := (Finset.range N).filter fun J => 1 ≤ rLJ rR J
    have hsplit : Finset.range N = S0 ∪ S1 := by
      ext J; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hJ; rcases lt_or_ge (rLJ rR J) 1 with h | h
        · left; exact ⟨hJ, h⟩
        · right; exact ⟨hJ, h⟩
      · rintro (⟨hJ, _⟩ | ⟨hJ, _⟩) <;> exact hJ
    rw [hsplit, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_lt.mpr h2 h1)]
    refine add_le_add ?_ ?_
    · have hS0_sub : S0 ⊆ if rLJ rR 0 < 1 then {0} else ∅ := by
        intro J hJ
        have hlt : rLJ rR J < 1 := (Finset.mem_filter.mp hJ).2
        have hJ0 : J = 0 := by
          by_contra hne
          have h1 : 1 ≤ J := Nat.pos_of_ne_zero hne
          have h2 : (2 : ℝ) ≤ rR ^ 2 + 2 * (J : ℝ) := by
            have : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast h1
            nlinarith [sq_nonneg rR]
          have h3 : (1 : ℝ) ≤ rLJ rR J := by
            unfold rLJ; exact Real.one_le_sqrt.mpr (by linarith)
          linarith
        subst hJ0
        simp [hlt]
      calc ∑ J ∈ S0, f J
          ≤ ∑ J ∈ (if rLJ rR 0 < 1 then ({0} : Finset ℕ) else ∅), f J :=
            Finset.sum_le_sum_of_subset hS0_sub
        _ = if rLJ rR 0 < 1 then f 0 else 0 := by split_ifs <;> simp
    · have hsub_biUnion : S1 ⊆ (Finset.Ico 1 M).biUnion (fun R => shellFinset rR R) := by
        intro J hJ
        have hJ_lt : J < N := Finset.mem_range.mp (Finset.mem_filter.mp hJ).1
        have hJ_ge1 : 1 ≤ rLJ rR J := (Finset.mem_filter.mp hJ).2
        rw [Finset.mem_biUnion]
        refine ⟨Nat.floor (rLJ rR J), ?_, ?_⟩
        · rw [Finset.mem_Ico]
          refine ⟨Nat.le_floor (by simpa using hJ_ge1), ?_⟩
          have hmono : rLJ rR J ≤ rLJ rR N := by
            unfold rLJ
            have : (J : ℝ) ≤ (N : ℝ) := by exact_mod_cast hJ_lt.le
            exact Real.sqrt_le_sqrt (by linarith)
          have hfl : Nat.floor (rLJ rR J) ≤ Nat.floor (rLJ rR N) := Nat.floor_mono hmono
          dsimp [M]; omega
        · rw [mem_shellFinset]
          exact ⟨Nat.floor_le (Real.sqrt_nonneg _), Nat.lt_floor_add_one _⟩
      have hdisj : Set.PairwiseDisjoint (Finset.Ico 1 M : Set ℕ) (fun R => shellFinset rR R) := by
        intro R1 _ R2 _ hne
        change Disjoint (shellFinset rR R1) (shellFinset rR R2)
        rw [Finset.disjoint_left]
        intro J h1 h2
        obtain ⟨hL1, hU1⟩ := mem_shellFinset.mp h1
        obtain ⟨hL2, hU2⟩ := mem_shellFinset.mp h2
        rcases lt_or_gt_of_ne hne with h | h
        · have : (R1 : ℝ) + 1 ≤ (R2 : ℝ) := by exact_mod_cast h
          linarith
        · have : (R2 : ℝ) + 1 ≤ (R1 : ℝ) := by exact_mod_cast h
          linarith
      calc ∑ J ∈ S1, f J
          ≤ ∑ J ∈ (Finset.Ico 1 M).biUnion (fun R => shellFinset rR R), f J :=
            Finset.sum_le_sum_of_subset hsub_biUnion
        _ = ∑ R ∈ Finset.Ico 1 M, ∑ J ∈ shellFinset rR R, f J :=
            Finset.sum_biUnion hdisj
        _ ≤ ∑ R ∈ Finset.range M, if 1 ≤ R then ∑ J ∈ shellFinset rR R, f J else 0 := by
            have hsub : Finset.Ico 1 M ⊆ Finset.range M := by
              intro R hR; rw [Finset.mem_Ico] at hR; exact Finset.mem_range.mpr hR.2
            calc ∑ R ∈ Finset.Ico 1 M, ∑ J ∈ shellFinset rR R, f J
                = ∑ R ∈ Finset.Ico 1 M, if 1 ≤ R then ∑ J ∈ shellFinset rR R, f J else 0 := by
                  refine Finset.sum_congr rfl fun R hR => ?_
                  rw [ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_Ico.mp hR).1 h)]
              _ ≤ ∑ R ∈ Finset.range M, if 1 ≤ R then ∑ J ∈ shellFinset rR R, f J else 0 :=
                  Finset.sum_le_sum_of_subset hsub
  exact hfin.trans (add_le_add le_rfl (sum_le_tsum (Finset.range M)))

lemma ofReal_integral_le_lintegral_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ENNReal.ofReal (∫ x, g x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  by_cases hint : Integrable g μ
  · rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hg)]
  · rw [integral_undef hint, ENNReal.ofReal_zero]; exact zero_le

lemma err_integral_le_spinITheta {a R : ℝ} (ha : 2 ≤ a) (hR : 1 ≤ R)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (hint17 : Integrable (fun p : ℝ × ℝ =>
      |Φ p| * Real.cosh (4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.1) *
        Real.cosh (4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.2))) :
    ∫ p : ℝ × ℝ, |Φ p| * (1 - mollR a R p.1) ≤
      2 * Real.exp (-(32 / 7) * π * Real.sqrt a * R) * spinITheta a (1 / 7) Φ := by
  have ha0 : 0 < a := by linarith
  have hR0 : 0 < R := by linarith
  have hpt : ∀ p : ℝ × ℝ,
      |Φ p| * (1 - mollR a R p.1) ≤
        (2 * Real.exp (-(32 / 7) * π * Real.sqrt a * R)) *
          (|Φ p| * Real.cosh (4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.1) *
            Real.cosh (4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.2)) := by
    intro p
    have hcosh1 : 1 ≤ Real.cosh (4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.1) := Real.one_le_cosh _
    have hcosh2 : 1 ≤ Real.cosh (4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.2) := Real.one_le_cosh _
    have hbound : 1 - mollR a R p.1 ≤
        2 * Real.exp (-(32 / 7) * π * Real.sqrt a * R) *
          Real.cosh (4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.1) *
          Real.cosh (4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.2) := by
      rcases le_or_gt |p.1| (8 * R) with hs | hs
      · have h1 := one_sub_mollR_le ha hR hs
        have hnn : 0 ≤ π * Real.sqrt a * R := by positivity
        have hexp : Real.exp (-36 * π * Real.sqrt a * R) ≤
            Real.exp (-(32 / 7) * π * Real.sqrt a * R) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : 1 - mollR a R p.1 ≤ 2 * Real.exp (-(32 / 7) * π * Real.sqrt a * R) :=
          h1.trans (by gcongr)
        have hprod : 1 ≤ Real.cosh (4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.1) *
            Real.cosh (4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.2) := by nlinarith
        calc 1 - mollR a R p.1
            ≤ 2 * Real.exp (-(32 / 7) * π * Real.sqrt a * R) * 1 := by linarith
          _ ≤ 2 * Real.exp (-(32 / 7) * π * Real.sqrt a * R) *
                (Real.cosh (4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.1) *
                  Real.cosh (4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.2)) := by gcongr
          _ = _ := by ring
      · have h1 : 1 - mollR a R p.1 ≤ 1 := by
          linarith [(mollR_nonneg_le_one ha0 hR0 p.1).1]
        have hcosh_exp : Real.exp ((32 / 7) * π * Real.sqrt a * R) / 2 ≤
            Real.cosh (4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.1) := by
          rw [← Real.cosh_abs, Real.cosh_eq]
          have harg : (32 / 7) * π * Real.sqrt a * R ≤
              |4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.1| := by
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * π * Real.sqrt a * (1 / 7 : ℝ))]
            have : 0 < π * Real.sqrt a := by positivity
            nlinarith
          have he1 : Real.exp ((32 / 7) * π * Real.sqrt a * R) ≤
              Real.exp |4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.1| := Real.exp_le_exp.mpr harg
          have he2 : 0 ≤ Real.exp (-|4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.1|) :=
            (Real.exp_pos _).le
          linarith
        have hcancel : 2 * Real.exp (-(32 / 7) * π * Real.sqrt a * R) *
            (Real.exp ((32 / 7) * π * Real.sqrt a * R) / 2) = 1 := by
          have : Real.exp (-(32 / 7) * π * Real.sqrt a * R) *
              Real.exp ((32 / 7) * π * Real.sqrt a * R) = 1 := by
            rw [← Real.exp_add]; simp
          linarith
        calc 1 - mollR a R p.1
            ≤ 1 := h1
          _ = 2 * Real.exp (-(32 / 7) * π * Real.sqrt a * R) *
                (Real.exp ((32 / 7) * π * Real.sqrt a * R) / 2) * 1 := by rw [hcancel, mul_one]
          _ ≤ 2 * Real.exp (-(32 / 7) * π * Real.sqrt a * R) *
                Real.cosh (4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.1) *
                Real.cosh (4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.2) := by gcongr
    calc |Φ p| * (1 - mollR a R p.1)
        ≤ |Φ p| * (2 * Real.exp (-(32 / 7) * π * Real.sqrt a * R) *
            Real.cosh (4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.1) *
            Real.cosh (4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.2)) :=
          mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
      _ = _ := by ring
  have hint_lhs : Integrable (fun p : ℝ × ℝ => |Φ p| * (1 - mollR a R p.1)) := by
    refine hΦ.int.abs.mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact (hΦ.cont.abs.mul (continuous_const.sub ((continuous_mollR ha0 hR0).comp continuous_fst))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_abs,
        abs_of_nonneg (sub_nonneg.mpr (mollR_nonneg_le_one ha0 hR0 p.1).2)]
      exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [(mollR_nonneg_le_one ha0 hR0 p.1).1])
  calc ∫ p : ℝ × ℝ, |Φ p| * (1 - mollR a R p.1)
      ≤ ∫ p : ℝ × ℝ, (2 * Real.exp (-(32 / 7) * π * Real.sqrt a * R)) *
          (|Φ p| * Real.cosh (4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.1) *
            Real.cosh (4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.2)) :=
        integral_mono hint_lhs (hint17.const_mul _) hpt
    _ = 2 * Real.exp (-(32 / 7) * π * Real.sqrt a * R) * spinITheta a (1 / 7) Φ := by
        rw [integral_const_mul]; rfl

/-! ### The four shell bounds as separate modular helpers -/

private noncomputable def shellErrTerm (a : ℝ) (Φ : ℝ × ℝ → ℝ) (R : ℕ) (rR : ℝ) : ENNReal :=
  if 1 ≤ R then
    ENNReal.ofReal (spinV1 a rR) *
      ∑ J ∈ shellFinset rR R,
        ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J *
          ∫ p : ℝ × ℝ, |Φ p| * (1 - mollR a (R : ℝ) p.1))
  else 0

private noncomputable def shellSmallTerm (a : ℝ) (Φ : ℝ × ℝ → ℝ) (R : ℕ) (rR uL : ℝ) : ENNReal :=
  if 1 ≤ R ∧ |uL| < (R : ℝ) / 2 then
    ENNReal.ofReal (spinV1 a rR) *
      (∑ J ∈ shellFinset rR R,
        ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J * |phiR a (R : ℝ) (rLJ rR J - uL)|)) *
      ENNReal.ofReal |Φ (uL, rR)|
  else 0

private noncomputable def shellBigTerm (a : ℝ) (Φ : ℝ × ℝ → ℝ) (R : ℕ) (rR uL : ℝ) : ENNReal :=
  if 1 ≤ R ∧ (R : ℝ) / 2 ≤ |uL| then
    ENNReal.ofReal (spinV1 a rR) *
      (∑ J ∈ shellFinset rR R,
        ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J * |phiR a (R : ℝ) (rLJ rR J - uL)|)) *
      ENNReal.ofReal |Φ (uL, rR)|
  else 0

private lemma nuV_core_bound {a B : ℝ} (ha : 2 ≤ a) (_hB : 0 ≤ B) {Φ : ℝ × ℝ → ℝ}
    (hLinf : ∀ p : ℝ × ℝ, |Φ p| ≤ B) :
    ∫⁻ rR in Ioi (0 : ℝ),
      ENNReal.ofReal (spinV1 a rR) *
        (if rLJ rR 0 < 1 then ENNReal.ofReal (spinV1 a (rLJ rR 0) / rLJ rR 0 * |Φ (rLJ rR 0, rR)|) else 0) ≤
    ENNReal.ofReal ((4 * π ^ 2 * Real.exp (2 * π * Real.sqrt a)) ^ 2 * B) := by
  have ha0 : 0 < a := by linarith
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hpt : ∀ rR : ℝ, 0 < rR →
      ENNReal.ofReal (spinV1 a rR) *
        (if rLJ rR 0 < 1 then ENNReal.ofReal (spinV1 a (rLJ rR 0) / rLJ rR 0 * |Φ (rLJ rR 0, rR)|) else 0) ≤
      (Ioo (0 : ℝ) 1).indicator (fun _ => ENNReal.ofReal ((4 * π ^ 2 * Real.exp (2 * π * Real.sqrt a)) ^ 2 * B)) rR := by
    intro rR hrR
    have hr0 : rLJ rR 0 = rR := by unfold rLJ; simp [Real.sqrt_sq hrR.le]
    rw [hr0]
    split_ifs with hlt
    · rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hrR, hlt⟩), ← ENNReal.ofReal_mul (spinV1_nonneg ha rR)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hV1_le : spinV1 a rR ≤ 4 * π ^ 2 * rR ^ 2 * Real.exp (2 * π * Real.sqrt a * rR) := by
        rw [← Da_sq_eq_spinV1 ha hrR.le]
        have h := Da_le ha (sq_nonneg rR)
        have hsq : Real.sqrt (a * rR ^ 2) = Real.sqrt a * rR := by
          rw [Real.sqrt_mul ha0.le, Real.sqrt_sq hrR.le]
        simpa [hsq, mul_assoc] using h
      have h2pi : 0 < 2 * π * Real.sqrt a := by positivity
      have hexp_le : Real.exp (2 * π * Real.sqrt a * rR) ≤ Real.exp (2 * π * Real.sqrt a) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hV1_b : spinV1 a rR ≤ 4 * π ^ 2 * Real.exp (2 * π * Real.sqrt a) := by
        have hr2 : rR ^ 2 ≤ 1 := by nlinarith
        have h1 : 4 * π ^ 2 * rR ^ 2 * Real.exp (2 * π * Real.sqrt a * rR) ≤
            4 * π ^ 2 * 1 * Real.exp (2 * π * Real.sqrt a) := by gcongr
        linarith
      have hV1_div : spinV1 a rR / rR ≤ 4 * π ^ 2 * Real.exp (2 * π * Real.sqrt a) := by
        rw [div_le_iff₀ hrR]
        have hr2 : rR ^ 2 ≤ rR := by nlinarith
        have h1 : 4 * π ^ 2 * rR ^ 2 * Real.exp (2 * π * Real.sqrt a * rR) ≤
            4 * π ^ 2 * rR * Real.exp (2 * π * Real.sqrt a) := by gcongr
        linarith
      have hPhi_b := hLinf (rR, rR)
      have hV1_nn : 0 ≤ spinV1 a rR := spinV1_nonneg ha rR
      calc spinV1 a rR * (spinV1 a rR / rR * |Φ (rR, rR)|)
          ≤ (4 * π ^ 2 * Real.exp (2 * π * Real.sqrt a)) *
              ((4 * π ^ 2 * Real.exp (2 * π * Real.sqrt a)) * B) := by gcongr
        _ = (4 * π ^ 2 * Real.exp (2 * π * Real.sqrt a)) ^ 2 * B := by ring
    · rw [mul_zero]; exact zero_le
  calc ∫⁻ rR in Ioi (0 : ℝ),
          ENNReal.ofReal (spinV1 a rR) *
            (if rLJ rR 0 < 1 then ENNReal.ofReal (spinV1 a (rLJ rR 0) / rLJ rR 0 * |Φ (rLJ rR 0, rR)|) else 0)
      ≤ ∫⁻ rR in Ioi (0 : ℝ),
          (Ioo (0 : ℝ) 1).indicator (fun _ => ENNReal.ofReal ((4 * π ^ 2 * Real.exp (2 * π * Real.sqrt a)) ^ 2 * B)) rR := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with rR hrR
        exact hpt rR hrR
    _ ≤ ∫⁻ rR : ℝ,
          (Ioo (0 : ℝ) 1).indicator (fun _ => ENNReal.ofReal ((4 * π ^ 2 * Real.exp (2 * π * Real.sqrt a)) ^ 2 * B)) rR :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal ((4 * π ^ 2 * Real.exp (2 * π * Real.sqrt a)) ^ 2 * B) * volume (Ioo (0 : ℝ) 1) := by
        rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const]
    _ = ENNReal.ofReal ((4 * π ^ 2 * Real.exp (2 * π * Real.sqrt a)) ^ 2 * B) := by
        simp [Real.volume_Ioo]

private lemma nuV_err_bound {a B : ℝ} (ha : 2 ≤ a) (hB : 0 ≤ B) {Φ : ℝ × ℝ → ℝ}
    (hΦ : SpinTestClass a Φ)
    (hint17 : Integrable (fun p : ℝ × ℝ =>
      |Φ p| * Real.cosh (4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.1) *
        Real.cosh (4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.2)))
    (hI17 : spinITheta a (1 / 7) Φ ≤ B) :
    (∑' R : ℕ, ∫⁻ rR in Ioi (0 : ℝ), shellErrTerm a Φ R rR) ≤
      ENNReal.ofReal (2 * Real.exp (4 * π * Real.sqrt a) * B *
        ∑' R : ℕ, ((R : ℝ) + 1) ^ 2 * Real.exp (-((4 / 7) * π * Real.sqrt a) * (R : ℝ))) := by
  have ha0 : 0 < a := by linarith
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hS_err_sum : Summable (fun R : ℕ =>
      ((R : ℝ) + 1) ^ 2 * Real.exp (-((4 / 7) * π * Real.sqrt a) * (R : ℝ))) :=
    summable_sq_mul_exp_neg (by positivity)
  have hshell : ∀ R : ℕ, ∫⁻ rR in Ioi (0 : ℝ), shellErrTerm a Φ R rR ≤
      ENNReal.ofReal (2 * Real.exp (4 * π * Real.sqrt a) * B *
        (((R : ℝ) + 1) ^ 2 * Real.exp (-((4 / 7) * π * Real.sqrt a) * (R : ℝ)))) := by
    intro R
    by_cases hR : 1 ≤ R
    · have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      have herr_R : ∫ p : ℝ × ℝ, |Φ p| * (1 - mollR a (R : ℝ) p.1) ≤
          2 * Real.exp (-(32 / 7) * π * Real.sqrt a * (R : ℝ)) * B :=
        (err_integral_le_spinITheta ha hR1 hΦ hint17).trans (by gcongr)
      have hpt : ∀ rR : ℝ, 0 < rR →
          shellErrTerm a Φ R rR ≤ (Ioo (0 : ℝ) ((R : ℝ) + 1)).indicator
            (fun _ => ENNReal.ofReal (2 * Real.exp (4 * π * Real.sqrt a) * B *
              (((R : ℝ) + 1) * Real.exp (-((4 / 7) * π * Real.sqrt a) * (R : ℝ))))) rR := by
        intro rR hrR
        dsimp only [shellErrTerm]
        rw [ite_eq_left_iff.mpr (fun h => absurd hR h)]
        by_cases hne : (shellFinset rR R).Nonempty
        · obtain ⟨J0, hJ0⟩ := hne
          have hrR_lt : rR < (R : ℝ) + 1 :=
            (rR_le_rLJ hrR.le J0).trans_lt (mem_shellFinset.mp hJ0).2
          rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hrR, hrR_lt⟩)]
          have h2pi : 0 < 2 * π * Real.sqrt a := by positivity
          have hV1R : spinV1 a rR ≤ Real.exp (2 * π * Real.sqrt a * ((R : ℝ) + 1)) :=
            (spinV1_le_exp ha hrR.le).trans (Real.exp_le_exp.mpr (by nlinarith))
          have hint_nn : 0 ≤ ∫ p : ℝ × ℝ, |Φ p| * (1 - mollR a (R : ℝ) p.1) :=
            integral_nonneg fun p => mul_nonneg (abs_nonneg _)
              (sub_nonneg.mpr (mollR_nonneg_le_one ha0 (by linarith) p.1).2)
          have hsum_le : ∑ J ∈ shellFinset rR R,
              ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J *
                ∫ p : ℝ × ℝ, |Φ p| * (1 - mollR a (R : ℝ) p.1)) ≤
              ENNReal.ofReal (((R : ℝ) + 1) * Real.exp (2 * π * Real.sqrt a * ((R : ℝ) + 1)) *
                (2 * Real.exp (-(32 / 7) * π * Real.sqrt a * (R : ℝ)) * B)) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun J _ => by
              have := spinV1_nonneg ha (rLJ rR J); have := rLJ_pos hrR J; positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hterm : ∀ J ∈ shellFinset rR R,
                spinV1 a (rLJ rR J) / rLJ rR J *
                  (∫ p : ℝ × ℝ, |Φ p| * (1 - mollR a (R : ℝ) p.1)) ≤
                Real.exp (2 * π * Real.sqrt a * ((R : ℝ) + 1)) *
                  (2 * Real.exp (-(32 / 7) * π * Real.sqrt a * (R : ℝ)) * B) := by
              intro J hJ
              obtain ⟨hL, hU⟩ := mem_shellFinset.mp hJ
              have hV1L : spinV1 a (rLJ rR J) / rLJ rR J ≤
                  Real.exp (2 * π * Real.sqrt a * ((R : ℝ) + 1)) := by
                have h1 : spinV1 a (rLJ rR J) / rLJ rR J ≤ spinV1 a (rLJ rR J) :=
                  div_le_self (spinV1_nonneg ha _) (by linarith)
                exact h1.trans ((spinV1_le_exp ha (rLJ_pos hrR J).le).trans
                  (Real.exp_le_exp.mpr (by nlinarith)))
              exact mul_le_mul hV1L herr_R hint_nn (Real.exp_pos _).le
            calc ∑ J ∈ shellFinset rR R,
                  spinV1 a (rLJ rR J) / rLJ rR J *
                    ∫ p : ℝ × ℝ, |Φ p| * (1 - mollR a (R : ℝ) p.1)
                ≤ ∑ _J ∈ shellFinset rR R,
                    (Real.exp (2 * π * Real.sqrt a * ((R : ℝ) + 1)) *
                      (2 * Real.exp (-(32 / 7) * π * Real.sqrt a * (R : ℝ)) * B)) :=
                  Finset.sum_le_sum hterm
              _ = ((shellFinset rR R).card : ℝ) *
                    (Real.exp (2 * π * Real.sqrt a * ((R : ℝ) + 1)) *
                      (2 * Real.exp (-(32 / 7) * π * Real.sqrt a * (R : ℝ)) * B)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ((R : ℝ) + 1) *
                    (Real.exp (2 * π * Real.sqrt a * ((R : ℝ) + 1)) *
                      (2 * Real.exp (-(32 / 7) * π * Real.sqrt a * (R : ℝ)) * B)) := by
                  gcongr; exact_mod_cast card_shellFinset_le rR R
              _ = _ := by ring
          refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hV1R) hsum_le).trans ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          have hexp_comb : Real.exp (2 * π * Real.sqrt a * ((R : ℝ) + 1)) *
              Real.exp (2 * π * Real.sqrt a * ((R : ℝ) + 1)) *
              Real.exp (-(32 / 7) * π * Real.sqrt a * (R : ℝ)) =
              Real.exp (4 * π * Real.sqrt a) *
                Real.exp (-((4 / 7) * π * Real.sqrt a) * (R : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc Real.exp (2 * π * Real.sqrt a * ((R : ℝ) + 1)) *
                (((R : ℝ) + 1) * Real.exp (2 * π * Real.sqrt a * ((R : ℝ) + 1)) *
                  (2 * Real.exp (-(32 / 7) * π * Real.sqrt a * (R : ℝ)) * B))
              = 2 * ((R : ℝ) + 1) * B *
                  (Real.exp (2 * π * Real.sqrt a * ((R : ℝ) + 1)) *
                    Real.exp (2 * π * Real.sqrt a * ((R : ℝ) + 1)) *
                    Real.exp (-(32 / 7) * π * Real.sqrt a * (R : ℝ))) := by ring
            _ = 2 * ((R : ℝ) + 1) * B *
                  (Real.exp (4 * π * Real.sqrt a) *
                    Real.exp (-((4 / 7) * π * Real.sqrt a) * (R : ℝ))) := by rw [hexp_comb]
            _ = 2 * Real.exp (4 * π * Real.sqrt a) * B *
                  (((R : ℝ) + 1) * Real.exp (-((4 / 7) * π * Real.sqrt a) * (R : ℝ))) := by ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, mul_zero]
          exact zero_le
      calc ∫⁻ rR in Ioi (0 : ℝ), shellErrTerm a Φ R rR
          ≤ ∫⁻ rR in Ioi (0 : ℝ), (Ioo (0 : ℝ) ((R : ℝ) + 1)).indicator
              (fun _ => ENNReal.ofReal (2 * Real.exp (4 * π * Real.sqrt a) * B *
                (((R : ℝ) + 1) * Real.exp (-((4 / 7) * π * Real.sqrt a) * (R : ℝ))))) rR := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with rR hrR
            exact hpt rR hrR
        _ ≤ ∫⁻ rR : ℝ, (Ioo (0 : ℝ) ((R : ℝ) + 1)).indicator
              (fun _ => ENNReal.ofReal (2 * Real.exp (4 * π * Real.sqrt a) * B *
                (((R : ℝ) + 1) * Real.exp (-((4 / 7) * π * Real.sqrt a) * (R : ℝ))))) rR :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (2 * Real.exp (4 * π * Real.sqrt a) * B *
              (((R : ℝ) + 1) * Real.exp (-((4 / 7) * π * Real.sqrt a) * (R : ℝ)))) *
              ENNReal.ofReal ((R : ℝ) + 1) := by
            rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo, sub_zero]
        _ = ENNReal.ofReal (2 * Real.exp (4 * π * Real.sqrt a) * B *
              (((R : ℝ) + 1) ^ 2 * Real.exp (-((4 / 7) * π * Real.sqrt a) * (R : ℝ)))) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    · have : ∀ rR, shellErrTerm a Φ R rR = 0 := fun rR => by simp [shellErrTerm, hR]
      simp_rw [this]
      rw [lintegral_zero]; exact zero_le
  calc (∑' R : ℕ, ∫⁻ rR in Ioi (0 : ℝ), shellErrTerm a Φ R rR)
      ≤ ∑' R : ℕ, ENNReal.ofReal (2 * Real.exp (4 * π * Real.sqrt a) * B *
          (((R : ℝ) + 1) ^ 2 * Real.exp (-((4 / 7) * π * Real.sqrt a) * (R : ℝ)))) :=
        tsum_le_tsum hshell
    _ = ENNReal.ofReal (∑' R : ℕ, 2 * Real.exp (4 * π * Real.sqrt a) * B *
          (((R : ℝ) + 1) ^ 2 * Real.exp (-((4 / 7) * π * Real.sqrt a) * (R : ℝ)))) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun R => by positivity) (hS_err_sum.mul_left _)]
    _ = ENNReal.ofReal (2 * Real.exp (4 * π * Real.sqrt a) * B *
          ∑' R : ℕ, ((R : ℝ) + 1) ^ 2 * Real.exp (-((4 / 7) * π * Real.sqrt a) * (R : ℝ))) := by
        rw [tsum_mul_left]

private lemma nuV_small_bound {a B : ℝ} (ha : 2 ≤ a) (_hB : 0 ≤ B) {Φ : ℝ × ℝ → ℝ}
    (hΦ : SpinTestClass a Φ) (hL1 : ∫ p : ℝ × ℝ, |Φ p| ≤ B) :
    ∫⁻ rR in Ioi (0 : ℝ), ∫⁻ uL : ℝ, (∑' R : ℕ, shellSmallTerm a Φ R rR uL) ≤
      ENNReal.ofReal ((∑' R : ℕ, 80 * (R : ℝ) * ((R : ℝ) + 1) *
        Real.exp (4 * π * Real.sqrt a * ((R : ℝ) + 1) -
          π * (R : ℝ) ^ 3 / (64 * Real.sqrt a))) * B) := by
  have ha0 : 0 < a := by linarith
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have h2pi : 0 < 2 * π * Real.sqrt a := by positivity
  let S_small : ℝ := ∑' R : ℕ, 80 * (R : ℝ) * ((R : ℝ) + 1) *
    Real.exp (4 * π * Real.sqrt a * ((R : ℝ) + 1) - π * (R : ℝ) ^ 3 / (64 * Real.sqrt a))
  have hS_small_sum := summable_small_uL_shell ha
  have hS_small_nn : 0 ≤ S_small := tsum_nonneg fun R => by positivity
  have hpt : ∀ rR : ℝ, 0 < rR → ∀ uL : ℝ,
      (∑' R : ℕ, shellSmallTerm a Φ R rR uL) ≤
        ENNReal.ofReal S_small * ENNReal.ofReal |Φ (uL, rR)| := by
    intro rR hrR uL
    have hterm : ∀ R : ℕ, shellSmallTerm a Φ R rR uL ≤
        ENNReal.ofReal (80 * (R : ℝ) * ((R : ℝ) + 1) *
          Real.exp (4 * π * Real.sqrt a * ((R : ℝ) + 1) -
            π * (R : ℝ) ^ 3 / (64 * Real.sqrt a))) * ENNReal.ofReal |Φ (uL, rR)| := by
      intro R
      dsimp only [shellSmallTerm]
      split_ifs with hcond
      · obtain ⟨hR, huL⟩ := hcond
        have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
        gcongr
        by_cases hne : (shellFinset rR R).Nonempty
        · obtain ⟨J0, hJ0⟩ := hne
          have hrR_lt : rR < (R : ℝ) + 1 :=
            (rR_le_rLJ hrR.le J0).trans_lt (mem_shellFinset.mp hJ0).2
          have hV1R : spinV1 a rR ≤ Real.exp (2 * π * Real.sqrt a * ((R : ℝ) + 1)) :=
            (spinV1_le_exp ha hrR.le).trans (Real.exp_le_exp.mpr (by nlinarith))
          have hsum_le : ∑ J ∈ shellFinset rR R,
              ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J * |phiR a (R : ℝ) (rLJ rR J - uL)|) ≤
              ENNReal.ofReal (((R : ℝ) + 1) * Real.exp (2 * π * Real.sqrt a * ((R : ℝ) + 1)) *
                (80 * (R : ℝ) * Real.exp (-π * (R : ℝ) ^ 3 / (64 * Real.sqrt a)))) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun J _ => by
              have := spinV1_nonneg ha (rLJ rR J); have := rLJ_pos hrR J; positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hJ_le : ∀ J ∈ shellFinset rR R,
                spinV1 a (rLJ rR J) / rLJ rR J * |phiR a (R : ℝ) (rLJ rR J - uL)| ≤
                  Real.exp (2 * π * Real.sqrt a * ((R : ℝ) + 1)) *
                    (80 * (R : ℝ) * Real.exp (-π * (R : ℝ) ^ 3 / (64 * Real.sqrt a))) := by
              intro J hJ
              obtain ⟨hL, hU⟩ := mem_shellFinset.mp hJ
              have hV1L : spinV1 a (rLJ rR J) / rLJ rR J ≤
                  Real.exp (2 * π * Real.sqrt a * ((R : ℝ) + 1)) := by
                have h1 : spinV1 a (rLJ rR J) / rLJ rR J ≤ spinV1 a (rLJ rR J) :=
                  div_le_self (spinV1_nonneg ha _) (by linarith)
                exact h1.trans ((spinV1_le_exp ha (rLJ_pos hrR J).le).trans
                  (Real.exp_le_exp.mpr (by nlinarith)))
              have hdist : (R : ℝ) / 2 ≤ |rLJ rR J - uL| := by
                have htri := abs_sub_abs_le_abs_sub (rLJ rR J) uL
                rw [abs_of_nonneg (rLJ_pos hrR J).le] at htri
                linarith
              have hphi : |phiR a (R : ℝ) (rLJ rR J - uL)| ≤
                  80 * (R : ℝ) * Real.exp (-π * (R : ℝ) ^ 3 / (64 * Real.sqrt a)) := by
                have h1 := abs_phiR_le ha0 hR1 (rLJ rR J - uL)
                have hden : (1 : ℝ) ≤ (1 + (R : ℝ) * |rLJ rR J - uL|) ^ 2 := by
                  have : 0 ≤ (R : ℝ) * |rLJ rR J - uL| := by positivity
                  nlinarith
                have hdiv : 80 * (R : ℝ) / (1 + (R : ℝ) * |rLJ rR J - uL|) ^ 2 ≤ 80 * (R : ℝ) :=
                  div_le_self (by positivity) hden
                have hexp : Real.exp (-π * ((R : ℝ) / (16 * Real.sqrt a)) * (rLJ rR J - uL) ^ 2) ≤
                    Real.exp (-π * (R : ℝ) ^ 3 / (64 * Real.sqrt a)) := by
                  refine Real.exp_le_exp.mpr ?_
                  have hsq : ((R : ℝ) / 2) ^ 2 ≤ (rLJ rR J - uL) ^ 2 := by
                    rw [← sq_abs (rLJ rR J - uL)]; gcongr
                  have hcoeff : 0 ≤ π * ((R : ℝ) / (16 * Real.sqrt a)) := by positivity
                  have hmul := mul_le_mul_of_nonneg_left hsq hcoeff
                  have heq : π * ((R : ℝ) / (16 * Real.sqrt a)) * ((R : ℝ) / 2) ^ 2 =
                      π * (R : ℝ) ^ 3 / (64 * Real.sqrt a) := by ring
                  have hlhs : -π * ((R : ℝ) / (16 * Real.sqrt a)) * (rLJ rR J - uL) ^ 2 =
                      -(π * ((R : ℝ) / (16 * Real.sqrt a)) * (rLJ rR J - uL) ^ 2) := by ring
                  have hrhs : -π * (R : ℝ) ^ 3 / (64 * Real.sqrt a) =
                      -(π * (R : ℝ) ^ 3 / (64 * Real.sqrt a)) := by ring
                  linarith
                calc |phiR a (R : ℝ) (rLJ rR J - uL)|
                    ≤ 80 * (R : ℝ) / (1 + (R : ℝ) * |rLJ rR J - uL|) ^ 2 *
                        Real.exp (-π * ((R : ℝ) / (16 * Real.sqrt a)) * (rLJ rR J - uL) ^ 2) := h1
                  _ ≤ (80 * (R : ℝ)) * Real.exp (-π * (R : ℝ) ^ 3 / (64 * Real.sqrt a)) := by
                      gcongr
              exact mul_le_mul hV1L hphi (abs_nonneg _) (Real.exp_pos _).le
            calc ∑ J ∈ shellFinset rR R,
                  spinV1 a (rLJ rR J) / rLJ rR J * |phiR a (R : ℝ) (rLJ rR J - uL)|
                ≤ ∑ _J ∈ shellFinset rR R,
                    (Real.exp (2 * π * Real.sqrt a * ((R : ℝ) + 1)) *
                      (80 * (R : ℝ) * Real.exp (-π * (R : ℝ) ^ 3 / (64 * Real.sqrt a)))) :=
                  Finset.sum_le_sum hJ_le
              _ = ((shellFinset rR R).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ((R : ℝ) + 1) * _ := by gcongr; exact_mod_cast card_shellFinset_le rR R
              _ = _ := by ring
          refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hV1R) hsum_le).trans ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          have hexp_c : Real.exp (2 * π * Real.sqrt a * ((R : ℝ) + 1)) *
              Real.exp (2 * π * Real.sqrt a * ((R : ℝ) + 1)) *
              Real.exp (-π * (R : ℝ) ^ 3 / (64 * Real.sqrt a)) =
              Real.exp (4 * π * Real.sqrt a * ((R : ℝ) + 1) -
                π * (R : ℝ) ^ 3 / (64 * Real.sqrt a)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc Real.exp (2 * π * Real.sqrt a * ((R : ℝ) + 1)) *
                (((R : ℝ) + 1) * Real.exp (2 * π * Real.sqrt a * ((R : ℝ) + 1)) *
                  (80 * (R : ℝ) * Real.exp (-π * (R : ℝ) ^ 3 / (64 * Real.sqrt a))))
              = 80 * (R : ℝ) * ((R : ℝ) + 1) *
                  (Real.exp (2 * π * Real.sqrt a * ((R : ℝ) + 1)) *
                    Real.exp (2 * π * Real.sqrt a * ((R : ℝ) + 1)) *
                    Real.exp (-π * (R : ℝ) ^ 3 / (64 * Real.sqrt a))) := by ring
            _ = 80 * (R : ℝ) * ((R : ℝ) + 1) *
                  Real.exp (4 * π * Real.sqrt a * ((R : ℝ) + 1) -
                    π * (R : ℝ) ^ 3 / (64 * Real.sqrt a)) := by rw [hexp_c]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, mul_zero]
          exact zero_le
      · exact zero_le
    calc (∑' R : ℕ, shellSmallTerm a Φ R rR uL)
        ≤ ∑' R : ℕ, ENNReal.ofReal (80 * (R : ℝ) * ((R : ℝ) + 1) *
            Real.exp (4 * π * Real.sqrt a * ((R : ℝ) + 1) -
              π * (R : ℝ) ^ 3 / (64 * Real.sqrt a))) * ENNReal.ofReal |Φ (uL, rR)| :=
          tsum_le_tsum hterm
      _ = (∑' R : ℕ, ENNReal.ofReal (80 * (R : ℝ) * ((R : ℝ) + 1) *
            Real.exp (4 * π * Real.sqrt a * ((R : ℝ) + 1) -
              π * (R : ℝ) ^ 3 / (64 * Real.sqrt a)))) * ENNReal.ofReal |Φ (uL, rR)| := by
          rw [ENNReal.tsum_mul_right]
      _ = ENNReal.ofReal S_small * ENNReal.ofReal |Φ (uL, rR)| := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun R => by positivity) hS_small_sum]
  calc ∫⁻ rR in Ioi (0 : ℝ), ∫⁻ uL : ℝ, (∑' R : ℕ, shellSmallTerm a Φ R rR uL)
      ≤ ∫⁻ rR in Ioi (0 : ℝ), ∫⁻ uL : ℝ, ENNReal.ofReal S_small * ENNReal.ofReal |Φ (uL, rR)| := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with rR hrR
        exact lintegral_mono (fun uL => hpt rR hrR uL)
    _ ≤ ∫⁻ rR : ℝ, ∫⁻ uL : ℝ, ENNReal.ofReal S_small * ENNReal.ofReal |Φ (uL, rR)| :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal S_small * ∫⁻ rR : ℝ, ∫⁻ uL : ℝ, ENNReal.ofReal |Φ (uL, rR)| := by
        have h1 : ∀ rR : ℝ, ∫⁻ uL : ℝ, ENNReal.ofReal S_small * ENNReal.ofReal |Φ (uL, rR)| =
            ENNReal.ofReal S_small * ∫⁻ uL : ℝ, ENNReal.ofReal |Φ (uL, rR)| :=
          fun rR => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        simp_rw [h1]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal S_small * ∫⁻ p : ℝ × ℝ, ENNReal.ofReal |Φ p| := by
        congr 1
        rw [Measure.volume_eq_prod,
          lintegral_prod_symm (fun p : ℝ × ℝ => ENNReal.ofReal |Φ p|)
            (ENNReal.measurable_ofReal.comp (measurable_abs.comp hΦ.cont.measurable)).aemeasurable]
    _ = ENNReal.ofReal S_small * ENNReal.ofReal (∫ p : ℝ × ℝ, |Φ p|) := by
        rw [ofReal_integral_eq_lintegral_ofReal hΦ.int.abs (Eventually.of_forall fun _ => abs_nonneg _)]
    _ ≤ ENNReal.ofReal S_small * ENNReal.ofReal B := by gcongr
    _ = ENNReal.ofReal (S_small * B) := by rw [← ENNReal.ofReal_mul hS_small_nn]

private lemma nuV_big_bound {a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    let c_a := (1 - Real.exp (-1)) ^ 2 / (8 * Real.sqrt a)
    let C_big := 76 * ((80 / c_a) * Real.exp (16 * π * a * Real.sqrt a))
    ∫⁻ rR in Ioi (0 : ℝ), ∫⁻ uL : ℝ, (∑' R : ℕ, shellBigTerm a Φ R rR uL) ≤
      ENNReal.ofReal (C_big * spinM2 a Φ) := by
  intro c_a C_big
  have ha0 : 0 < a := by linarith
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have h2pi : 0 < 2 * π * Real.sqrt a := by positivity
  have hc_a_pos : 0 < c_a := by
    dsimp [c_a]
    have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have : 0 < (1 - Real.exp (-1)) ^ 2 := sq_pos_of_pos (by linarith)
    positivity
  let C_abs : ℝ := (80 / c_a) * Real.exp (16 * π * a * Real.sqrt a)
  have hCabs_nn : 0 ≤ C_abs := by dsimp [C_abs]; positivity
  have hpt : ∀ rR : ℝ, 0 < rR → ∀ uL : ℝ,
      (∑' R : ℕ, shellBigTerm a Φ R rR uL) ≤
        ENNReal.ofReal C_big * ENNReal.ofReal (|Φ (uL, rR)| * spinV1 a uL * spinV1 a rR) := by
    intro rR hrR uL
    have hterm : ∀ R : ℕ, shellBigTerm a Φ R rR uL ≤
        (ENNReal.ofReal C_abs * ENNReal.ofReal (|Φ (uL, rR)| * spinV1 a uL * spinV1 a rR)) *
          (if 1 ≤ R then ∑ J ∈ shellFinset rR R,
            ENNReal.ofReal (1 / (1 + (R : ℝ) * |rLJ rR J - uL|) ^ 2) else 0) := by
      intro R
      dsimp only [shellBigTerm]
      split_ifs with hcond hR1
      · obtain ⟨hR, huL⟩ := hcond
        have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
        have huL_half : 1 / 2 ≤ |uL| := by linarith
        have hV1u := spinV1_lower_ge_half ha huL_half
        have hV1_abs_le : ∀ J ∈ shellFinset rR R,
            spinV1 a (rLJ rR J) / rLJ rR J * |phiR a (R : ℝ) (rLJ rR J - uL)| ≤
              C_abs * spinV1 a uL * (1 / (1 + (R : ℝ) * |rLJ rR J - uL|) ^ 2) := by
          intro J hJ
          obtain ⟨hL, _⟩ := mem_shellFinset.mp hJ
          have hphi := abs_phiR_le ha0 hR_ge1 (rLJ rR J - uL)
          have hV1L : spinV1 a (rLJ rR J) ≤ Real.exp (2 * π * Real.sqrt a * rLJ rR J) :=
            spinV1_le_exp ha (rLJ_pos hrR J).le
          have htri : rLJ rR J ≤ |uL| + |rLJ rR J - uL| := by
            have := abs_sub_abs_le_abs_sub (rLJ rR J) uL
            rw [abs_of_nonneg (rLJ_pos hrR J).le] at this
            linarith
          have hexp_split : Real.exp (2 * π * Real.sqrt a * rLJ rR J) ≤
              Real.exp (2 * π * Real.sqrt a * |uL|) *
                Real.exp (2 * π * Real.sqrt a * |rLJ rR J - uL|) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by nlinarith)
          have hexp_u : Real.exp (2 * π * Real.sqrt a * |uL|) ≤ c_a⁻¹ * spinV1 a uL := by
            rw [inv_mul_eq_div, le_div_iff₀ hc_a_pos]
            linarith [hV1u]
          have habs_g := gaussian_absorb (w := rLJ rR J - uL) ha hR_ge1
          have hexp_comb : Real.exp (2 * π * Real.sqrt a * |rLJ rR J - uL|) *
              Real.exp (-π * ((R : ℝ) / (16 * Real.sqrt a)) * (rLJ rR J - uL) ^ 2) ≤
              Real.exp (16 * π * a * Real.sqrt a) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith)
          have hRdiv : (80 * (R : ℝ)) / rLJ rR J ≤ 80 := by
            rw [div_le_iff₀ (rLJ_pos hrR J)]; nlinarith
          have h1 : spinV1 a (rLJ rR J) ≤
              Real.exp (2 * π * Real.sqrt a * |uL|) *
                Real.exp (2 * π * Real.sqrt a * |rLJ rR J - uL|) := hV1L.trans hexp_split
          have h2 : 0 ≤ spinV1 a (rLJ rR J) / rLJ rR J :=
            div_nonneg (spinV1_nonneg ha _) (rLJ_pos hrR J).le
          have h3 : 0 ≤ 80 * (R : ℝ) / rLJ rR J := div_nonneg (by positivity) (rLJ_pos hrR J).le
          have h4 : 0 ≤ c_a⁻¹ * spinV1 a uL := mul_nonneg (inv_nonneg.mpr hc_a_pos.le) (spinV1_nonneg ha uL)
          have h5 : 0 ≤ (1 : ℝ) / (1 + (R : ℝ) * |rLJ rR J - uL|) ^ 2 := by positivity
          have h6 : 0 ≤ Real.exp (2 * π * Real.sqrt a * |uL|) := (Real.exp_pos _).le
          have h7 : 0 ≤ Real.exp (2 * π * Real.sqrt a * |rLJ rR J - uL|) *
              Real.exp (-π * ((R : ℝ) / (16 * Real.sqrt a)) * (rLJ rR J - uL) ^ 2) := by positivity
          calc spinV1 a (rLJ rR J) / rLJ rR J * |phiR a (R : ℝ) (rLJ rR J - uL)|
              ≤ (Real.exp (2 * π * Real.sqrt a * |uL|) *
                  Real.exp (2 * π * Real.sqrt a * |rLJ rR J - uL|)) / rLJ rR J *
                  ((80 * (R : ℝ)) / (1 + (R : ℝ) * |rLJ rR J - uL|) ^ 2 *
                    Real.exp (-π * ((R : ℝ) / (16 * Real.sqrt a)) * (rLJ rR J - uL) ^ 2)) :=
                mul_le_mul (div_le_div_of_nonneg_right h1 (rLJ_pos hrR J).le) hphi (abs_nonneg _)
                  (div_nonneg (by positivity) (rLJ_pos hrR J).le)
            _ = ((80 * (R : ℝ)) / rLJ rR J) *
                  Real.exp (2 * π * Real.sqrt a * |uL|) *
                  (Real.exp (2 * π * Real.sqrt a * |rLJ rR J - uL|) *
                    Real.exp (-π * ((R : ℝ) / (16 * Real.sqrt a)) * (rLJ rR J - uL) ^ 2)) *
                  (1 / (1 + (R : ℝ) * |rLJ rR J - uL|) ^ 2) := by ring
            _ ≤ 80 * (c_a⁻¹ * spinV1 a uL) * Real.exp (16 * π * a * Real.sqrt a) *
                  (1 / (1 + (R : ℝ) * |rLJ rR J - uL|) ^ 2) := by
                have hA : ((80 * (R : ℝ)) / rLJ rR J) * Real.exp (2 * π * Real.sqrt a * |uL|) ≤
                    80 * (c_a⁻¹ * spinV1 a uL) := mul_le_mul hRdiv hexp_u h6 (by norm_num)
                have hB : (((80 * (R : ℝ)) / rLJ rR J) * Real.exp (2 * π * Real.sqrt a * |uL|)) *
                    (Real.exp (2 * π * Real.sqrt a * |rLJ rR J - uL|) *
                      Real.exp (-π * ((R : ℝ) / (16 * Real.sqrt a)) * (rLJ rR J - uL) ^ 2)) ≤
                    (80 * (c_a⁻¹ * spinV1 a uL)) * Real.exp (16 * π * a * Real.sqrt a) :=
                  mul_le_mul hA hexp_comb h7 (by positivity)
                exact mul_le_mul_of_nonneg_right hB h5
            _ = C_abs * spinV1 a uL * (1 / (1 + (R : ℝ) * |rLJ rR J - uL|) ^ 2) := by
                dsimp [C_abs]; rw [div_eq_mul_inv]; ring
        have hsum_le : ∑ J ∈ shellFinset rR R,
            ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J * |phiR a (R : ℝ) (rLJ rR J - uL)|) ≤
            ENNReal.ofReal (C_abs * spinV1 a uL) *
              ∑ J ∈ shellFinset rR R, ENNReal.ofReal (1 / (1 + (R : ℝ) * |rLJ rR J - uL|) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun J hJ => ?_
          rw [← ENNReal.ofReal_mul (mul_nonneg hCabs_nn (spinV1_nonneg ha uL))]
          exact ENNReal.ofReal_le_ofReal (hV1_abs_le J hJ)
        calc ENNReal.ofReal (spinV1 a rR) *
              (∑ J ∈ shellFinset rR R,
                ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J * |phiR a (R : ℝ) (rLJ rR J - uL)|)) *
              ENNReal.ofReal |Φ (uL, rR)|
            ≤ ENNReal.ofReal (spinV1 a rR) *
                (ENNReal.ofReal (C_abs * spinV1 a uL) *
                  ∑ J ∈ shellFinset rR R, ENNReal.ofReal (1 / (1 + (R : ℝ) * |rLJ rR J - uL|) ^ 2)) *
                ENNReal.ofReal |Φ (uL, rR)| := by gcongr
          _ = (ENNReal.ofReal C_abs * ENNReal.ofReal (|Φ (uL, rR)| * spinV1 a uL * spinV1 a rR)) *
                ∑ J ∈ shellFinset rR R, ENNReal.ofReal (1 / (1 + (R : ℝ) * |rLJ rR J - uL|) ^ 2) := by
              have hV1u_nn : 0 ≤ spinV1 a uL := spinV1_nonneg ha uL
              rw [ENNReal.ofReal_mul hCabs_nn,
                ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) hV1u_nn),
                ENNReal.ofReal_mul (abs_nonneg _)]
              ring
      · exact absurd hcond.1 hR1
      · exact zero_le
      · exact zero_le
    calc (∑' R : ℕ, shellBigTerm a Φ R rR uL)
        ≤ ∑' R : ℕ, (ENNReal.ofReal C_abs * ENNReal.ofReal (|Φ (uL, rR)| * spinV1 a uL * spinV1 a rR)) *
            (if 1 ≤ R then ∑ J ∈ shellFinset rR R,
              ENNReal.ofReal (1 / (1 + (R : ℝ) * |rLJ rR J - uL|) ^ 2) else 0) :=
          tsum_le_tsum hterm
      _ = (ENNReal.ofReal C_abs * ENNReal.ofReal (|Φ (uL, rR)| * spinV1 a uL * spinV1 a rR)) *
            (∑' R : ℕ, if 1 ≤ R then ∑ J ∈ shellFinset rR R,
              ENNReal.ofReal (1 / (1 + (R : ℝ) * |rLJ rR J - uL|) ^ 2) else 0) := by
          rw [ENNReal.tsum_mul_left]
      _ ≤ (ENNReal.ofReal C_abs * ENNReal.ofReal (|Φ (uL, rR)| * spinV1 a uL * spinV1 a rR)) * 76 := by
          gcongr; exact lattice_shell_tsum_le rR uL
      _ = ENNReal.ofReal C_big * ENNReal.ofReal (|Φ (uL, rR)| * spinV1 a uL * spinV1 a rR) := by
          have h76 : (76 : ENNReal) = ENNReal.ofReal 76 := by norm_num
          rw [h76]
          have : ENNReal.ofReal C_abs * ENNReal.ofReal (|Φ (uL, rR)| * spinV1 a uL * spinV1 a rR) *
              ENNReal.ofReal 76 =
              (ENNReal.ofReal 76 * ENNReal.ofReal C_abs) *
                ENNReal.ofReal (|Φ (uL, rR)| * spinV1 a uL * spinV1 a rR) := by ring
          rw [this, ← ENNReal.ofReal_mul (by norm_num)]
  have hV1_meas : Measurable (spinV1 a) := by unfold spinV1; fun_prop
  have hM2_meas : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (|Φ p| * spinV1 a p.1 * spinV1 a p.2)) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_abs.comp hΦ.cont.measurable).mul (hV1_meas.comp measurable_fst)).mul
        (hV1_meas.comp measurable_snd))
  calc ∫⁻ rR in Ioi (0 : ℝ), ∫⁻ uL : ℝ, (∑' R : ℕ, shellBigTerm a Φ R rR uL)
      ≤ ∫⁻ rR in Ioi (0 : ℝ), ∫⁻ uL : ℝ,
          ENNReal.ofReal C_big * ENNReal.ofReal (|Φ (uL, rR)| * spinV1 a uL * spinV1 a rR) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with rR hrR
        exact lintegral_mono (fun uL => hpt rR hrR uL)
    _ ≤ ∫⁻ rR : ℝ, ∫⁻ uL : ℝ,
          ENNReal.ofReal C_big * ENNReal.ofReal (|Φ (uL, rR)| * spinV1 a uL * spinV1 a rR) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal C_big * ∫⁻ rR : ℝ, ∫⁻ uL : ℝ,
          ENNReal.ofReal (|Φ (uL, rR)| * spinV1 a uL * spinV1 a rR) := by
        have h1 : ∀ rR : ℝ, ∫⁻ uL : ℝ,
              ENNReal.ofReal C_big * ENNReal.ofReal (|Φ (uL, rR)| * spinV1 a uL * spinV1 a rR) =
            ENNReal.ofReal C_big * ∫⁻ uL : ℝ,
              ENNReal.ofReal (|Φ (uL, rR)| * spinV1 a uL * spinV1 a rR) :=
          fun rR => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        simp_rw [h1]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal C_big * ∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal (|Φ p| * spinV1 a p.1 * spinV1 a p.2) := by
        congr 1
        rw [Measure.volume_eq_prod, lintegral_prod_symm _ hM2_meas.aemeasurable]
    _ = ENNReal.ofReal C_big * ENNReal.ofReal (spinM2 a Φ) := by
        rw [spinM2, ofReal_integral_eq_lintegral_ofReal hΦ.int_M2
          (Eventually.of_forall fun p =>
            mul_nonneg (mul_nonneg (abs_nonneg _) (spinV1_nonneg ha p.1)) (spinV1_nonneg ha p.2))]
    _ = ENNReal.ofReal (C_big * spinM2 a Φ) := by
        rw [← ENNReal.ofReal_mul (by positivity)]

private lemma measurable_shellErrTerm {a : ℝ} {Φ : ℝ × ℝ → ℝ} (R : ℕ) :
    Measurable (shellErrTerm a Φ R) := by
  unfold shellErrTerm
  by_cases hR : 1 ≤ R
  · simp only [ite_eq_left_iff.mpr (fun h => absurd hR h)]
    have hV1 : Measurable (spinV1 a) := by unfold spinV1; fun_prop
    refine (ENNReal.measurable_ofReal.comp hV1).mul ?_
    have heq : (fun rR : ℝ => ∑ J ∈ shellFinset rR R,
        ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J *
          ∫ p : ℝ × ℝ, |Φ p| * (1 - mollR a (R : ℝ) p.1))) =
        fun rR => ∑ J ∈ Finset.range ((R + 1) ^ 2 + 1),
          if (R : ℝ) ≤ rLJ rR J ∧ rLJ rR J < (R : ℝ) + 1 then
            ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J *
              ∫ p : ℝ × ℝ, |Φ p| * (1 - mollR a (R : ℝ) p.1))
          else 0 := by
      ext rR; unfold shellFinset; rw [Finset.sum_filter]
    rw [heq]
    refine Finset.measurable_sum _ fun J _ => ?_
    have hrLJ : Measurable (fun rR : ℝ => rLJ rR J) := by unfold rLJ; fun_prop
    have hm : MeasurableSet {rR : ℝ | (R : ℝ) ≤ rLJ rR J ∧ rLJ rR J < (R : ℝ) + 1} :=
      (measurableSet_le measurable_const hrLJ).inter (measurableSet_lt hrLJ measurable_const)
    exact Measurable.ite hm
      (ENNReal.measurable_ofReal.comp (((hV1.comp hrLJ).div hrLJ).mul measurable_const))
      measurable_const
  · simp only [ite_eq_right_iff.mpr (fun h => absurd h hR)]; exact measurable_const

private lemma measurable_shellSmallTerm {a : ℝ} {Φ : ℝ × ℝ → ℝ} (hΦ : Continuous Φ) (R : ℕ) :
    Measurable (fun q : ℝ × ℝ => shellSmallTerm a Φ R q.1 q.2) := by
  have hV1 : Measurable (spinV1 a) := by unfold spinV1; fun_prop
  have hsum : Measurable (fun q : ℝ × ℝ => ∑ J ∈ shellFinset q.1 R,
      ENNReal.ofReal (spinV1 a (rLJ q.1 J) / rLJ q.1 J * |phiR a (R : ℝ) (rLJ q.1 J - q.2)|)) := by
    have heq : (fun q : ℝ × ℝ => ∑ J ∈ shellFinset q.1 R,
        ENNReal.ofReal (spinV1 a (rLJ q.1 J) / rLJ q.1 J * |phiR a (R : ℝ) (rLJ q.1 J - q.2)|)) =
        fun q => ∑ J ∈ Finset.range ((R + 1) ^ 2 + 1),
          if (R : ℝ) ≤ rLJ q.1 J ∧ rLJ q.1 J < (R : ℝ) + 1 then
            ENNReal.ofReal (spinV1 a (rLJ q.1 J) / rLJ q.1 J * |phiR a (R : ℝ) (rLJ q.1 J - q.2)|)
          else 0 := by
      ext q; unfold shellFinset; rw [Finset.sum_filter]
    rw [heq]
    refine Finset.measurable_sum _ fun J _ => ?_
    have hrLJ : Measurable (fun q : ℝ × ℝ => rLJ q.1 J) := by unfold rLJ; fun_prop
    have hm : MeasurableSet {q : ℝ × ℝ | (R : ℝ) ≤ rLJ q.1 J ∧ rLJ q.1 J < (R : ℝ) + 1} :=
      (measurableSet_le measurable_const hrLJ).inter (measurableSet_lt hrLJ measurable_const)
    refine Measurable.ite hm ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp (((hV1.comp hrLJ).div hrLJ).mul
      (measurable_abs.comp ((continuous_phiR a (R : ℝ)).measurable.comp (hrLJ.sub measurable_snd))))
  have hcond_m : MeasurableSet {q : ℝ × ℝ | 1 ≤ R ∧ |q.2| < (R : ℝ) / 2} :=
    (MeasurableSet.const _).inter (measurableSet_lt (measurable_abs.comp measurable_snd) measurable_const)
  refine Measurable.ite hcond_m ?_ measurable_const
  exact ((ENNReal.measurable_ofReal.comp (hV1.comp measurable_fst)).mul hsum).mul
    (ENNReal.measurable_ofReal.comp (measurable_abs.comp (hΦ.measurable.comp measurable_swap)))

private lemma measurable_shellBigTerm {a : ℝ} {Φ : ℝ × ℝ → ℝ} (hΦ : Continuous Φ) (R : ℕ) :
    Measurable (fun q : ℝ × ℝ => shellBigTerm a Φ R q.1 q.2) := by
  have hV1 : Measurable (spinV1 a) := by unfold spinV1; fun_prop
  have hsum : Measurable (fun q : ℝ × ℝ => ∑ J ∈ shellFinset q.1 R,
      ENNReal.ofReal (spinV1 a (rLJ q.1 J) / rLJ q.1 J * |phiR a (R : ℝ) (rLJ q.1 J - q.2)|)) := by
    have heq : (fun q : ℝ × ℝ => ∑ J ∈ shellFinset q.1 R,
        ENNReal.ofReal (spinV1 a (rLJ q.1 J) / rLJ q.1 J * |phiR a (R : ℝ) (rLJ q.1 J - q.2)|)) =
        fun q => ∑ J ∈ Finset.range ((R + 1) ^ 2 + 1),
          if (R : ℝ) ≤ rLJ q.1 J ∧ rLJ q.1 J < (R : ℝ) + 1 then
            ENNReal.ofReal (spinV1 a (rLJ q.1 J) / rLJ q.1 J * |phiR a (R : ℝ) (rLJ q.1 J - q.2)|)
          else 0 := by
      ext q; unfold shellFinset; rw [Finset.sum_filter]
    rw [heq]
    refine Finset.measurable_sum _ fun J _ => ?_
    have hrLJ : Measurable (fun q : ℝ × ℝ => rLJ q.1 J) := by unfold rLJ; fun_prop
    have hm : MeasurableSet {q : ℝ × ℝ | (R : ℝ) ≤ rLJ q.1 J ∧ rLJ q.1 J < (R : ℝ) + 1} :=
      (measurableSet_le measurable_const hrLJ).inter (measurableSet_lt hrLJ measurable_const)
    refine Measurable.ite hm ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp (((hV1.comp hrLJ).div hrLJ).mul
      (measurable_abs.comp ((continuous_phiR a (R : ℝ)).measurable.comp (hrLJ.sub measurable_snd))))
  have hcond_m : MeasurableSet {q : ℝ × ℝ | 1 ≤ R ∧ (R : ℝ) / 2 ≤ |q.2|} :=
    (MeasurableSet.const _).inter (measurableSet_le measurable_const (measurable_abs.comp measurable_snd))
  refine Measurable.ite hcond_m ?_ measurable_const
  exact ((ENNReal.measurable_ofReal.comp (hV1.comp measurable_fst)).mul hsum).mul
    (ENNReal.measurable_ofReal.comp (measurable_abs.comp (hΦ.measurable.comp measurable_swap)))

private lemma nuV_shell_pt {a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    {rR : ℝ} (hrR : 0 < rR) :
    ENNReal.ofReal (spinV1 a rR) *
      (∑' R : ℕ, if 1 ≤ R then ∑ J ∈ shellFinset rR R,
        ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J * |Φ (rLJ rR J, rR)|) else 0) ≤
    (∑' R : ℕ, shellErrTerm a Φ R rR) +
      (∫⁻ uL : ℝ, ∑' R : ℕ, shellSmallTerm a Φ R rR uL) +
      (∫⁻ uL : ℝ, ∑' R : ℕ, shellBigTerm a Φ R rR uL) := by
  have ha0 : 0 < a := by linarith
  rw [← ENNReal.tsum_mul_left]
  have hterm_R : ∀ R : ℕ,
      ENNReal.ofReal (spinV1 a rR) *
        (if 1 ≤ R then ∑ J ∈ shellFinset rR R,
          ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J * |Φ (rLJ rR J, rR)|) else 0) ≤
      shellErrTerm a Φ R rR +
        (∫⁻ uL : ℝ, shellSmallTerm a Φ R rR uL) +
        (∫⁻ uL : ℝ, shellBigTerm a Φ R rR uL) := by
    intro R
    by_cases hR : 1 ≤ R
    · have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      rw [ite_eq_left_iff.mpr (fun h => absurd hR h)]
      have hJ_bound : ∀ J ∈ shellFinset rR R,
          ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J * |Φ (rLJ rR J, rR)|) ≤
            ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J *
              ∫ p : ℝ × ℝ, |Φ p| * (1 - mollR a (R : ℝ) p.1)) +
            ∫⁻ uL : ℝ, ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J *
              |phiR a (R : ℝ) (rLJ rR J - uL)|) * ENNReal.ofReal |Φ (uL, rR)| := by
        intro J _
        have hdec := abs_Phi_le_conv_add_err ha0 hR1 hΦ (rLJ rR J) rR
        have hfac_nn : 0 ≤ spinV1 a (rLJ rR J) / rLJ rR J :=
          div_nonneg (spinV1_nonneg ha _) (rLJ_pos hrR J).le
        have hmul := mul_le_mul_of_nonneg_left hdec hfac_nn
        have hconv_nn : 0 ≤ ∫ uL : ℝ, |Φ (uL, rR)| * |phiR a (R : ℝ) (rLJ rR J - uL)| :=
          integral_nonneg fun _ => by positivity
        have herr_nn : 0 ≤ ∫ p : ℝ × ℝ, |Φ p| * (1 - mollR a (R : ℝ) p.1) :=
          integral_nonneg fun p => mul_nonneg (abs_nonneg _)
            (sub_nonneg.mpr (mollR_nonneg_le_one ha0 (by linarith) p.1).2)
        calc ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J * |Φ (rLJ rR J, rR)|)
            ≤ ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J *
                (∫ uL : ℝ, |Φ (uL, rR)| * |phiR a (R : ℝ) (rLJ rR J - uL)|) +
                spinV1 a (rLJ rR J) / rLJ rR J *
                  (∫ p : ℝ × ℝ, |Φ p| * (1 - mollR a (R : ℝ) p.1))) := by
              refine ENNReal.ofReal_le_ofReal ?_; linarith
          _ = ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J *
                ∫ p : ℝ × ℝ, |Φ p| * (1 - mollR a (R : ℝ) p.1)) +
              ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J) *
                ENNReal.ofReal (∫ uL : ℝ, |Φ (uL, rR)| * |phiR a (R : ℝ) (rLJ rR J - uL)|) := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hfac_nn,
                add_comm]
          _ ≤ ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J *
                ∫ p : ℝ × ℝ, |Φ p| * (1 - mollR a (R : ℝ) p.1)) +
              ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J) *
                ∫⁻ uL : ℝ, ENNReal.ofReal (|Φ (uL, rR)| * |phiR a (R : ℝ) (rLJ rR J - uL)|) := by
              gcongr
              exact ofReal_integral_le_lintegral_ofReal (fun _ => by positivity)
          _ = ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J *
                ∫ p : ℝ × ℝ, |Φ p| * (1 - mollR a (R : ℝ) p.1)) +
              ∫⁻ uL : ℝ, ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J *
                |phiR a (R : ℝ) (rLJ rR J - uL)|) * ENNReal.ofReal |Φ (uL, rR)| := by
              congr 1
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine lintegral_congr fun uL => ?_
              rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul hfac_nn]; ring
      have hsum_J : ∑ J ∈ shellFinset rR R,
          ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J * |Φ (rLJ rR J, rR)|) ≤
          (∑ J ∈ shellFinset rR R,
            ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J *
              ∫ p : ℝ × ℝ, |Φ p| * (1 - mollR a (R : ℝ) p.1))) +
          ∫⁻ uL : ℝ, (∑ J ∈ shellFinset rR R,
            ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J * |phiR a (R : ℝ) (rLJ rR J - uL)|)) *
            ENNReal.ofReal |Φ (uL, rR)| := by
        calc ∑ J ∈ shellFinset rR R,
              ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J * |Φ (rLJ rR J, rR)|)
            ≤ (∑ J ∈ shellFinset rR R,
                ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J *
                  ∫ p : ℝ × ℝ, |Φ p| * (1 - mollR a (R : ℝ) p.1))) +
              ∑ J ∈ shellFinset rR R,
                ∫⁻ uL : ℝ, ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J *
                  |phiR a (R : ℝ) (rLJ rR J - uL)|) * ENNReal.ofReal |Φ (uL, rR)| := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_le_sum hJ_bound
          _ = _ := by
              congr 1
              have hfin_sum : ∀ (S : Finset ℕ) (F : ℕ → ℝ → ENNReal),
                  (∀ J ∈ S, Measurable (F J)) →
                  ∑ J ∈ S, ∫⁻ uL : ℝ, F J uL = ∫⁻ uL : ℝ, ∑ J ∈ S, F J uL := by
                intro S F hF
                classical
                induction S using Finset.induction_on with
                | empty => simp
                | insert a s ha ih =>
                  rw [Finset.sum_insert ha, ih (fun J hJ => hF J (Finset.mem_insert_of_mem hJ)),
                    ← lintegral_add_left (hF a (Finset.mem_insert_self _ _))]
                  refine lintegral_congr fun uL => by rw [Finset.sum_insert ha]
              rw [hfin_sum (shellFinset rR R)
                (fun J uL => ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J *
                  |phiR a (R : ℝ) (rLJ rR J - uL)|) * ENNReal.ofReal |Φ (uL, rR)|)
                (fun J _ => (ENNReal.measurable_ofReal.comp
                  (measurable_const.mul (measurable_abs.comp
                    ((continuous_phiR a (R : ℝ)).measurable.comp (measurable_const.sub measurable_id))))).mul
                  (ENNReal.measurable_ofReal.comp (measurable_abs.comp
                    (hΦ.cont.measurable.comp (measurable_id.prodMk measurable_const)))))]
              refine lintegral_congr fun uL => by rw [Finset.sum_mul]
      have hconv_split :
          ENNReal.ofReal (spinV1 a rR) *
            ∫⁻ uL : ℝ, (∑ J ∈ shellFinset rR R,
              ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J * |phiR a (R : ℝ) (rLJ rR J - uL)|)) *
              ENNReal.ofReal |Φ (uL, rR)| =
          (∫⁻ uL : ℝ, shellSmallTerm a Φ R rR uL) + (∫⁻ uL : ℝ, shellBigTerm a Φ R rR uL) := by
        have hsm_m : Measurable (fun uL : ℝ => shellSmallTerm a Φ R rR uL) :=
          (measurable_shellSmallTerm hΦ.cont R).comp (measurable_const.prodMk measurable_id)
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left hsm_m]
        refine lintegral_congr fun uL => ?_
        dsimp only [shellSmallTerm, shellBigTerm]
        rcases lt_or_ge |uL| ((R : ℝ) / 2) with hlt | hge
        · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hR, hlt⟩ h),
            ite_eq_right_iff.mpr (fun h => absurd h.2 (not_le.mpr hlt)), add_zero, mul_assoc]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h.2 (not_lt.mpr hge)),
            ite_eq_left_iff.mpr (fun h => absurd ⟨hR, hge⟩ h), zero_add, mul_assoc]
      calc ENNReal.ofReal (spinV1 a rR) *
            ∑ J ∈ shellFinset rR R,
              ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J * |Φ (rLJ rR J, rR)|)
          ≤ ENNReal.ofReal (spinV1 a rR) *
              ((∑ J ∈ shellFinset rR R,
                ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J *
                  ∫ p : ℝ × ℝ, |Φ p| * (1 - mollR a (R : ℝ) p.1))) +
              ∫⁻ uL : ℝ, (∑ J ∈ shellFinset rR R,
                ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J * |phiR a (R : ℝ) (rLJ rR J - uL)|)) *
                ENNReal.ofReal |Φ (uL, rR)|) := by gcongr
        _ = shellErrTerm a Φ R rR +
              ((∫⁻ uL : ℝ, shellSmallTerm a Φ R rR uL) + (∫⁻ uL : ℝ, shellBigTerm a Φ R rR uL)) := by
            rw [mul_add, hconv_split]; dsimp only [shellErrTerm]
            rw [ite_eq_left_iff.mpr (fun h => absurd hR h)]
        _ = shellErrTerm a Φ R rR +
              (∫⁻ uL : ℝ, shellSmallTerm a Φ R rR uL) + (∫⁻ uL : ℝ, shellBigTerm a Φ R rR uL) := by
            rw [add_assoc]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hR), mul_zero]
      exact zero_le
  have hsm_ae : ∀ R : ℕ, AEMeasurable (fun uL : ℝ => shellSmallTerm a Φ R rR uL) volume :=
    fun R => ((measurable_shellSmallTerm hΦ.cont R).comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hbg_ae : ∀ R : ℕ, AEMeasurable (fun uL : ℝ => shellBigTerm a Φ R rR uL) volume :=
    fun R => ((measurable_shellBigTerm hΦ.cont R).comp (measurable_const.prodMk measurable_id)).aemeasurable
  calc (∑' R : ℕ, ENNReal.ofReal (spinV1 a rR) *
          (if 1 ≤ R then ∑ J ∈ shellFinset rR R,
            ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J * |Φ (rLJ rR J, rR)|) else 0))
      ≤ ∑' R : ℕ, (shellErrTerm a Φ R rR +
          (∫⁻ uL : ℝ, shellSmallTerm a Φ R rR uL) +
          (∫⁻ uL : ℝ, shellBigTerm a Φ R rR uL)) :=
        tsum_le_tsum hterm_R
    _ = (∑' R : ℕ, shellErrTerm a Φ R rR) +
          (∑' R : ℕ, ∫⁻ uL : ℝ, shellSmallTerm a Φ R rR uL) +
          (∑' R : ℕ, ∫⁻ uL : ℝ, shellBigTerm a Φ R rR uL) := by
        rw [tsum_add, tsum_add]
    _ = (∑' R : ℕ, shellErrTerm a Φ R rR) +
          (∫⁻ uL : ℝ, ∑' R : ℕ, shellSmallTerm a Φ R rR uL) +
          (∫⁻ uL : ℝ, ∑' R : ℕ, shellBigTerm a Φ R rR uL) := by
        rw [← lintegral_tsum hsm_ae, ← lintegral_tsum hbg_ae]

/-! ### Main theorem: `nu_V` half of `eq:L0b` (`spinnotes:L0b`(1)) -/

/-- **`nu_V` half of `spinnotes:L0b`(1) (`eq:L0b`)**:
for every `a ≥ 2`, there exists `C > 0` depending only on `a` such that for every
`Φ ∈ SpinTestClass a`, `spinEvalT Φ` is `nuV a`-integrable and
`∫ p, |spinEvalT Φ p| ∂(nuV a) ≤ C * spinM2 a Φ`. -/
theorem nuV_trace_bound {a : ℝ} (ha : 2 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      Integrable (spinEvalT Φ) (nuV a) ∧
      Integrable (fun p : ℝ × ℝ => |spinEvalT Φ p|) (nuV a) ∧
      ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(nuV a) ≤ C * spinM2 a Φ := by
  have ha0 : 0 < a := by linarith
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hc25 : 25 ≤ 12 * a + 1 := by linarith
  obtain ⟨C17, hC17_pos, hS24⟩ := spinS24.1 hc25 (show (0 : ℝ) < 1 / 7 by norm_num)
    (show (1 / 7 : ℝ) < 1 / 2 by norm_num)
  have ha_eq : (12 * a + 1 - 1) / 12 = a := by ring
  let C_core : ℝ := (4 * π ^ 2 * Real.exp (2 * π * Real.sqrt a)) ^ 2 * C17
  let S_err : ℝ := ∑' R : ℕ, ((R : ℝ) + 1) ^ 2 * Real.exp (-((4 / 7) * π * Real.sqrt a) * (R : ℝ))
  let C_err : ℝ := 2 * Real.exp (4 * π * Real.sqrt a) * C17 * S_err
  let S_small : ℝ := ∑' R : ℕ, 80 * (R : ℝ) * ((R : ℝ) + 1) *
    Real.exp (4 * π * Real.sqrt a * ((R : ℝ) + 1) - π * (R : ℝ) ^ 3 / (64 * Real.sqrt a))
  let C_small : ℝ := S_small * C17
  let c_a : ℝ := (1 - Real.exp (-1)) ^ 2 / (8 * Real.sqrt a)
  have hc_a_pos : 0 < c_a := by
    dsimp [c_a]
    have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have : 0 < (1 - Real.exp (-1)) ^ 2 := sq_pos_of_pos (by linarith)
    positivity
  let C_big : ℝ := 76 * ((80 / c_a) * Real.exp (16 * π * a * Real.sqrt a))
  let C_tot : ℝ := 8 * (C_core + C_err + C_small + C_big)
  have hS_err_nn : 0 ≤ S_err := tsum_nonneg fun R => by positivity
  have hS_small_nn : 0 ≤ S_small := tsum_nonneg fun R => by positivity
  have hC_core_pos : 0 < C_core := by dsimp [C_core]; positivity
  have hC_tot_pos : 0 < C_tot := by
    dsimp [C_tot]
    have h1 : 0 ≤ C_err := by dsimp [C_err]; positivity
    have h2 : 0 ≤ C_small := by dsimp [C_small]; positivity
    have h3 : 0 < C_big := by dsimp [C_big]; positivity
    linarith
  refine ⟨C_tot, hC_tot_pos, fun {Φ} hΦ => ?_⟩
  have hΦ' : SpinTestClass ((12 * a + 1 - 1) / 12) Φ := by rwa [ha_eq]
  obtain ⟨hint17', hI17', -, -, -, -⟩ := hS24 hΦ'
  rw [ha_eq] at hint17' hI17'
  have hM2_nn : 0 ≤ spinM2 a Φ := spinM2_nonneg ha Φ
  have hB_nn : 0 ≤ C17 * spinM2 a Φ := mul_nonneg hC17_pos.le hM2_nn
  have hL1_le : ∫ p : ℝ × ℝ, |Φ p| ≤ C17 * spinM2 a Φ := by
    have h1 : ∫ p : ℝ × ℝ, |Φ p| ≤ spinITheta a (1 / 7) Φ := by
      unfold spinITheta
      refine integral_mono hΦ.int.abs hint17' fun p => ?_
      have hc1 : 1 ≤ Real.cosh (4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.1) := Real.one_le_cosh _
      have hc2 : 1 ≤ Real.cosh (4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.2) := Real.one_le_cosh _
      have hprod : 1 ≤ Real.cosh (4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.1) *
          Real.cosh (4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.2) := by nlinarith
      calc |Φ p| = |Φ p| * 1 := (mul_one _).symm
        _ ≤ |Φ p| * (Real.cosh (4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.1) *
              Real.cosh (4 * π * Real.sqrt a * (1 / 7 : ℝ) * p.2)) :=
            mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
        _ = _ := by ring
    exact h1.trans hI17'
  have hLinf_le : ∀ p : ℝ × ℝ, |Φ p| ≤ C17 * spinM2 a Φ := fun p =>
    (spinTestClass_abs_le_integral_abs hΦ p).trans hL1_le
  have hD4 := lintegral_abs_nuV_le ha hΦ.cont.measurable hΦ.d4_inv
  have hcore := nuV_core_bound ha hB_nn hLinf_le
  have herr := nuV_err_bound ha hB_nn hΦ hint17' hI17'
  have hsmall := nuV_small_bound ha hB_nn hΦ hL1_le
  have hbig := nuV_big_bound ha hΦ
  have hinner : ∫⁻ rR in Ioi (0 : ℝ),
      ENNReal.ofReal (spinV1 a rR) *
        ∑' J : ℕ, ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J * |Φ (rLJ rR J, rR)|) ≤
      ENNReal.ofReal ((C_core + C_err + C_small + C_big) * spinM2 a Φ) := by
    have hm_core : Measurable (fun rR : ℝ => ENNReal.ofReal (spinV1 a rR) *
        (if rLJ rR 0 < 1 then ENNReal.ofReal (spinV1 a (rLJ rR 0) / rLJ rR 0 * |Φ (rLJ rR 0, rR)|) else 0)) := by
      have hV1 : Measurable (spinV1 a) := by unfold spinV1; fun_prop
      have hr0 : Measurable (fun rR : ℝ => rLJ rR 0) := by unfold rLJ; fun_prop
      refine (ENNReal.measurable_ofReal.comp hV1).mul
        (Measurable.ite (measurableSet_lt hr0 measurable_const) ?_ measurable_const)
      exact ENNReal.measurable_ofReal.comp (((hV1.comp hr0).div hr0).mul
        (measurable_abs.comp (hΦ.cont.measurable.comp (hr0.prodMk measurable_id))))
    have hm_err : Measurable (fun rR : ℝ => ∑' R : ℕ, shellErrTerm a Φ R rR) :=
      Measurable.tsum (fun R => measurable_shellErrTerm R)
    have hm_small : Measurable (fun rR : ℝ => ∫⁻ uL : ℝ, ∑' R : ℕ, shellSmallTerm a Φ R rR uL) :=
      Measurable.lintegral_prod_right (Measurable.tsum (fun R => measurable_shellSmallTerm hΦ.cont R))
    have hm_ce : Measurable (fun rR : ℝ =>
        ENNReal.ofReal (spinV1 a rR) *
          (if rLJ rR 0 < 1 then ENNReal.ofReal (spinV1 a (rLJ rR 0) / rLJ rR 0 * |Φ (rLJ rR 0, rR)|) else 0) +
        ∑' R : ℕ, shellErrTerm a Φ R rR) := hm_core.add hm_err
    have hm_ces : Measurable (fun rR : ℝ =>
        (ENNReal.ofReal (spinV1 a rR) *
          (if rLJ rR 0 < 1 then ENNReal.ofReal (spinV1 a (rLJ rR 0) / rLJ rR 0 * |Φ (rLJ rR 0, rR)|) else 0) +
        ∑' R : ℕ, shellErrTerm a Φ R rR) +
        ∫⁻ uL : ℝ, ∑' R : ℕ, shellSmallTerm a Φ R rR uL) := hm_ce.add hm_small
    have h1 : ∫⁻ rR in Ioi (0 : ℝ),
        ENNReal.ofReal (spinV1 a rR) *
          ∑' J : ℕ, ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J * |Φ (rLJ rR J, rR)|) ≤
        (∫⁻ rR in Ioi (0 : ℝ), ENNReal.ofReal (spinV1 a rR) *
          (if rLJ rR 0 < 1 then ENNReal.ofReal (spinV1 a (rLJ rR 0) / rLJ rR 0 * |Φ (rLJ rR 0, rR)|) else 0)) +
        (∫⁻ rR in Ioi (0 : ℝ), ∑' R : ℕ, shellErrTerm a Φ R rR) +
        (∫⁻ rR in Ioi (0 : ℝ), ∫⁻ uL : ℝ, ∑' R : ℕ, shellSmallTerm a Φ R rR uL) +
        (∫⁻ rR in Ioi (0 : ℝ), ∫⁻ uL : ℝ, ∑' R : ℕ, shellBigTerm a Φ R rR uL) := by
      rw [← lintegral_add_left hm_core, ← lintegral_add_left hm_ce, ← lintegral_add_left hm_ces]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with rR hrR
      calc ENNReal.ofReal (spinV1 a rR) *
            ∑' J : ℕ, ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J * |Φ (rLJ rR J, rR)|)
          ≤ ENNReal.ofReal (spinV1 a rR) *
              ((if rLJ rR 0 < 1 then ENNReal.ofReal (spinV1 a (rLJ rR 0) / rLJ rR 0 * |Φ (rLJ rR 0, rR)|) else 0) +
              ∑' R : ℕ, if 1 ≤ R then ∑ J ∈ shellFinset rR R,
                ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J * |Φ (rLJ rR J, rR)|) else 0) := by
            gcongr; exact tsum_nat_le_zero_add_shells rR _
        _ = ENNReal.ofReal (spinV1 a rR) *
              (if rLJ rR 0 < 1 then ENNReal.ofReal (spinV1 a (rLJ rR 0) / rLJ rR 0 * |Φ (rLJ rR 0, rR)|) else 0) +
            ENNReal.ofReal (spinV1 a rR) *
              (∑' R : ℕ, if 1 ≤ R then ∑ J ∈ shellFinset rR R,
                ENNReal.ofReal (spinV1 a (rLJ rR J) / rLJ rR J * |Φ (rLJ rR J, rR)|) else 0) := by
            rw [mul_add]
        _ ≤ ENNReal.ofReal (spinV1 a rR) *
              (if rLJ rR 0 < 1 then ENNReal.ofReal (spinV1 a (rLJ rR 0) / rLJ rR 0 * |Φ (rLJ rR 0, rR)|) else 0) +
            ((∑' R : ℕ, shellErrTerm a Φ R rR) +
              (∫⁻ uL : ℝ, ∑' R : ℕ, shellSmallTerm a Φ R rR uL) +
              (∫⁻ uL : ℝ, ∑' R : ℕ, shellBigTerm a Φ R rR uL)) := by
            gcongr; exact nuV_shell_pt ha hΦ hrR
        _ = _ := by ac_rfl
    rw [lintegral_tsum (fun R => (measurable_shellErrTerm R).aemeasurable)] at h1
    have hsum4 : ENNReal.ofReal ((4 * π ^ 2 * Real.exp (2 * π * Real.sqrt a)) ^ 2 * (C17 * spinM2 a Φ)) +
        ENNReal.ofReal (2 * Real.exp (4 * π * Real.sqrt a) * (C17 * spinM2 a Φ) * S_err) +
        ENNReal.ofReal (S_small * (C17 * spinM2 a Φ)) +
        ENNReal.ofReal (C_big * spinM2 a Φ) =
        ENNReal.ofReal ((C_core + C_err + C_small + C_big) * spinM2 a Φ) := by
      have ha1 : 0 ≤ (4 * π ^ 2 * Real.exp (2 * π * Real.sqrt a)) ^ 2 * (C17 * spinM2 a Φ) := by positivity
      have ha2 : 0 ≤ 2 * Real.exp (4 * π * Real.sqrt a) * (C17 * spinM2 a Φ) * S_err := by positivity
      have ha3 : 0 ≤ S_small * (C17 * spinM2 a Φ) := by positivity
      have ha4 : 0 ≤ C_big * spinM2 a Φ := mul_nonneg (by dsimp [C_big]; positivity) hM2_nn
      rw [← ENNReal.ofReal_add ha1 ha2, ← ENNReal.ofReal_add (add_nonneg ha1 ha2) ha3,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg ha1 ha2) ha3) ha4]
      congr 1; dsimp [C_core, C_err, C_small]; ring
    exact h1.trans ((add_le_add (add_le_add (add_le_add hcore herr) hsmall) hbig).trans_eq hsum4)
  have hlint_le : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal |spinEvalT Φ p| ∂(nuV a) ≤
      ENNReal.ofReal (C_tot * spinM2 a Φ) := by
    calc ∫⁻ p : ℝ × ℝ, ENNReal.ofReal |spinEvalT Φ p| ∂(nuV a)
        ≤ 8 * ENNReal.ofReal ((C_core + C_err + C_small + C_big) * spinM2 a Φ) :=
          hD4.trans (by gcongr)
      _ = ENNReal.ofReal (C_tot * spinM2 a Φ) := by
          have h8 : (8 : ENNReal) = ENNReal.ofReal 8 := by norm_num
          rw [h8, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; dsimp [C_tot]; ring
  have hEval_cont : Continuous (spinEvalT Φ) := by
    unfold spinEvalT
    exact hΦ.cont.comp ((Real.continuous_sqrt.comp (continuous_const.mul continuous_fst)).prodMk
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_snd)))
  have hfin : ∫⁻ p : ℝ × ℝ, ‖spinEvalT Φ p‖ₑ ∂(nuV a) < ⊤ := by
    have heq : (fun p : ℝ × ℝ => ‖spinEvalT Φ p‖ₑ) = fun p => ENNReal.ofReal |spinEvalT Φ p| := by
      ext p; rw [Real.eNorm_eq_ofReal_abs]
    rw [heq]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  have hint_eval : Integrable (spinEvalT Φ) (nuV a) :=
    ⟨hEval_cont.aestronglyMeasurable, hfin⟩
  have hint_abs : Integrable (fun p : ℝ × ℝ => |spinEvalT Φ p|) (nuV a) := hint_eval.abs
  refine ⟨hint_eval, hint_abs, ?_⟩
  have hboch : ENNReal.ofReal (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(nuV a)) ≤
      ENNReal.ofReal (C_tot * spinM2 a Φ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_abs (Eventually.of_forall fun _ => abs_nonneg _)]
    exact hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_tot_pos.le hM2_nn)).mp hboch

/-! ### Axiom check -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.nuV_trace_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.nuV_trace_bound

end FormalResearch.ModularBootstrap.Spin.SpinZ
