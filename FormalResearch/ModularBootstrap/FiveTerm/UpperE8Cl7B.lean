module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Cl7A
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8VacB

/-!
# FIVE-U package E8, part 30: the sums beyond `N_split` (`E8 (v)`, V2)

`cl7_sums`: with `N ≥ 1`, `K_1 ≥ ∑' Π_n(0)/(a_1 - a_n)` and `K_2 ≥ ∑'_{m} Π_{2N+1+m}(0)`,

`|∑'_m Re W(a_{N+1+m})/Ai'(a_{N+1+m})² - ∑_{N < n ≤ 2N} Π_n(0)| ≤ |d| K_1 + K_2`,

since `Re W(a_n; d)/Ai'(a_n)² = Π_n(0) (1 - d/(a_1 - a_n))` for `n ≥ 2` (`wtip_at_zero`), `Π_n(0) ≥ 0` (`pi0_nonneg`) and the
summability of `vac_decomp`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.Upper.Window

/-- **The sums beyond `N_split`.** -/
theorem cl7_sums (P : UpperParams) (c d : ℝ) {K1 K2 : ℝ} (hN : 1 ≤ Nsplit P.toCutoffParams c)
    (hS : ∑' m : ℕ, Pi0 P c (m + 2) / (airyZero 1 - airyZero (m + 2)) ≤ K1)
    (hTl : ∑' m : ℕ, Pi0 P c (2 * Nsplit P.toCutoffParams c + 1 + m) ≤ K2) :
    |(∑' m : ℕ, (Wtip P c d (airyZero (Nsplit P.toCutoffParams c + 1 + m) : ℂ)).re /
          airyAi' (airyZero (Nsplit P.toCutoffParams c + 1 + m)) ^ 2) -
        ∑ n ∈ Finset.Icc (Nsplit P.toCutoffParams c + 1) (2 * Nsplit P.toCutoffParams c), Pi0 P c n| ≤
      |d| * K1 + K2 := by
  set N := Nsplit P.toCutoffParams c with hNdef
  obtain ⟨-, hsq, hsqg, -⟩ := vac_decomp P c d hN
  have hg : ∀ n : ℕ, 2 ≤ n → 0 < airyZero 1 - airyZero n := fun n hn => by
    have := airyZero_lt_of_lt (n := 1) (m := n) le_rfl (by omega)
    linarith
  -- functions of `n`
  set q : ℕ → ℝ := fun n => Pi0 P c n / (airyZero 1 - airyZero n) with hq
  have hsqn : Summable (fun n : ℕ => Pi0 P c n) := (summable_nat_add_iff 2).mp hsq
  have hsqgn : Summable q := (summable_nat_add_iff 2).mp hsqg
  have hS1 : Summable (fun m : ℕ => Pi0 P c (N + 1 + m)) := by
    have := (summable_nat_add_iff (N + 1)).mpr hsqn
    exact this.congr fun m => by rw [add_comm]
  have hS2 : Summable (fun m : ℕ => q (N + 1 + m)) := by
    have := (summable_nat_add_iff (N + 1)).mpr hsqgn
    exact this.congr fun m => by rw [add_comm]
  -- the terms
  have hterm : ∀ m : ℕ, (Wtip P c d (airyZero (N + 1 + m) : ℂ)).re / airyAi' (airyZero (N + 1 + m)) ^ 2 =
      Pi0 P c (N + 1 + m) - d * q (N + 1 + m) := by
    intro m
    obtain ⟨T, -, -, h1, h2⟩ := wtip_at_zero P c (n := N + 1 + m) (by omega)
    rw [h1 d, hq]
    simp only
    rw [← h2]
    ring
  rw [tsum_congr hterm, hS1.tsum_sub (hS2.mul_left d), tsum_mul_left]
  -- the first sum splits at `N`
  have hsplit := hS1.sum_add_tsum_nat_add N
  have hfin : ∑ i ∈ Finset.range N, Pi0 P c (N + 1 + i) =
      ∑ n ∈ Finset.Icc (N + 1) (2 * N), Pi0 P c n := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr (by congr 1; omega) fun i _ => rfl
  have htail : ∑' m : ℕ, Pi0 P c (N + 1 + (m + N)) = ∑' m : ℕ, Pi0 P c (2 * N + 1 + m) :=
    tsum_congr fun m => by congr 1; omega
  rw [htail, hfin] at hsplit
  -- nonnegativity and the bound on the `q` sum
  have hq0 : ∀ n : ℕ, 2 ≤ n → 0 ≤ q n := fun n hn =>
    div_nonneg (pi0_nonneg P c n hn) (hg n hn).le
  have hqs : ∑' m : ℕ, q (N + 1 + m) ≤ K1 := by
    refine le_trans ?_ hS
    have hinj : Function.Injective (fun m : ℕ => N - 1 + m) := fun a b h => by simpa using h
    refine hS2.tsum_le_tsum_of_inj (fun m : ℕ => N - 1 + m) hinj
      (fun m _ => hq0 (m + 2) (by omega)) (fun m => le_of_eq ?_) hsqg
    show q (N + 1 + m) = q (N - 1 + m + 2)
    rw [show N - 1 + m + 2 = N + 1 + m by omega]
  have hq0s : 0 ≤ ∑' m : ℕ, q (N + 1 + m) := tsum_nonneg fun m => hq0 _ (by omega)
  have hT0 : 0 ≤ ∑' m : ℕ, Pi0 P c (2 * N + 1 + m) := tsum_nonneg fun m => pi0_nonneg P c _ (by omega)
  have habs : |d * ∑' m : ℕ, q (N + 1 + m)| ≤ |d| * K1 := by
    rw [abs_mul, abs_of_nonneg hq0s]
    exact mul_le_mul_of_nonneg_left hqs (abs_nonneg d)
  rw [abs_le] at habs ⊢
  constructor <;> linarith only [habs, hsplit, hT0, hTl]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.cl7_sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cl7_sums

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
