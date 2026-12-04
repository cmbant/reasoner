module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2EMsite
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Sum

/-!
# FIVE-U package E2, part 9: the detuning sum

`∑_{k ≥ 2} ε_k² e^{-π|s_k - X|} ≤ C λ` (`detune_sum_le`) for pair widths `ε_k ≤ min(C_1 λ, χ'(k)/4)`: for `k ≤ A_0 + 1`
use `χ'(k) ≤ K λ k^{-1/3}` and `∑ k^{-1/3} ≤ (3/2) n^{2/3}`; for `k > A_0 + 1` use the Riemann sum bound
`riemann_sum_le`.  Class: proved.
-/

@[expose] public section

open Complex Filter Set Topology MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE2
open UpperDesign OuterStrip UpperE1

lemma rpow_neg_third_step (n : ℕ) :
    ((n : ℝ) + 1) ^ (-(1 / 3) : ℝ) ≤ 3 / 2 * (((n : ℝ) + 1) ^ (2 / 3 : ℝ) - (n : ℝ) ^ (2 / 3 : ℝ)) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hb := _root_.rpow_one_add_le_one_add_mul_self (s := -(1 / ((n : ℝ) + 1))) (p := 2 / 3)
    (by rw [neg_le_neg_iff]; exact (div_le_one hn1).mpr (by linarith)) (by norm_num) (by norm_num)
  have e1 : (1 : ℝ) + -(1 / ((n : ℝ) + 1)) = (n : ℝ) / ((n : ℝ) + 1) := by field_simp; ring
  rw [e1, Real.div_rpow hn0 hn1.le] at hb
  have e2 : ((n : ℝ) + 1) ^ (-(1 / 3) : ℝ) = ((n : ℝ) + 1) ^ (2 / 3 : ℝ) / ((n : ℝ) + 1) := by
    rw [show (-(1 / 3) : ℝ) = 2 / 3 - 1 by norm_num, Real.rpow_sub hn1, Real.rpow_one]
  have hq : 0 < ((n : ℝ) + 1) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn1 _
  rw [div_le_iff₀ hq] at hb
  rw [e2, div_le_iff₀ hn1]
  have h3 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ ((n : ℝ) + 1) ^ (2 / 3 : ℝ) * (1 + 2 / 3 * -(1 / ((n : ℝ) + 1))) := by
    rw [mul_comm]; exact hb
  have e3 : ((n : ℝ) + 1) ^ (2 / 3 : ℝ) * (1 + 2 / 3 * -(1 / ((n : ℝ) + 1))) =
      ((n : ℝ) + 1) ^ (2 / 3 : ℝ) - 2 / 3 * (((n : ℝ) + 1) ^ (2 / 3 : ℝ) / ((n : ℝ) + 1)) := by
    field_simp; ring
  rw [e3] at h3
  have e4 : ((n : ℝ) + 1) ^ (2 / 3 : ℝ) / ((n : ℝ) + 1) * ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ (2 / 3 : ℝ) := by
    field_simp
  nlinarith only [h3, e4, hn1, hq]

lemma sum_rpow_neg_third_le (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ((k : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) ≤ 3 / 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have := rpow_neg_third_step n
    push_cast
    linarith only [ih, this]

/-- **The detuning sum** over `D : OuterStripDatum`:
`∑_{k ≥ 2} ε_k² e^{-π|s_k - X|} ≤ (3/8 K C_1 + e M²) λ`. -/
theorem detune_sum_leOf (D : OuterStripDatum) (P : CutoffParams) : ∃ K M : ℝ, 1 ≤ K ∧ 1 ≤ M ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ C1 : ℝ, 0 ≤ C1 → ∀ c : ℝ, c1 ≤ c → ∀ (ε s : ℕ → ℝ) (X : ℝ) (N : ℕ),
      (2 * N : ℝ) ≤ kTip / 4 * c - 1 →
      (∀ k : ℕ, 2 ≤ k → 0 ≤ ε k ∧ ε k ≤ C1 * lam c ∧ ε k ≤ xj1Of D P c k / 4 ∧ ε k ≤ 1 / 8) →
      (∀ k : ℕ, 2 * N < k → s k = chiShOf D P c k) →
      Summable (fun j : ℕ => Real.exp (-(π * s (j + 2)))) →
      Summable (fun j : ℕ => ε (j + 2) ^ 2 * gX X (s (j + 2))) ∧
        ∑' j : ℕ, ε (j + 2) ^ 2 * gX X (s (j + 2)) ≤ (3 / 8 * K * C1 + Real.exp 1 * M ^ 2) * lam c := by
  obtain ⟨K, M, hK, hM, c1s, hc1s, hsite⟩ := chiShOf_site_bounds D P
  obtain ⟨c1c, hc1c, hcal⟩ := chiShOf_calculus D P
  refine ⟨K, M, hK, hM, max c1s c1c, le_trans hc1s (le_max_left _ _), fun C1 hC1 c hc ε s X N hN hε hs hsum => ?_⟩
  have hcs : c1s ≤ c := (le_max_left _ _).trans hc
  have hcc : c1c ≤ c := (le_max_right _ _).trans hc
  obtain ⟨hA, hr1, hr2, hratio, hMc, hlamA, hlamA2, hclam⟩ := hsite c hcs
  obtain ⟨hj, hpos⟩ := hcal c hcc
  have hjet : ∀ a : ℝ, 3 / 4 < a → HasDerivAt (chiShOf D P c) (xj1Of D P c a) a := fun a ha => (hj a ha).1
  have hmono := chiShOf_strictMonoOn hjet hpos
  have hk := kTip_pos
  have hc0 : 0 < c := by
    by_contra h; push Not at h
    have : kTip / 4 * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  set A0 : ℝ := kTip / 4 * c - 1 with hA0
  -- summability
  set W : ℕ → ℝ := fun j => ε (j + 2) ^ 2 * gX X (s (j + 2)) with hW
  have hW0 : ∀ j, 0 ≤ W j := fun j => mul_nonneg (sq_nonneg _) (gX_nonneg _ _)
  have hsumm : Summable W := by
    refine Summable.of_nonneg_of_le hW0 (fun j => ?_) (hsum.mul_left (1 / 64 * Real.exp (π * |X|)))
    obtain ⟨h0, -, -, h3⟩ := hε (j + 2) (by omega)
    have h4 : ε (j + 2) ^ 2 ≤ (1 / 8) ^ 2 := pow_le_pow_left₀ h0 h3 2
    have h5 : gX X (s (j + 2)) ≤ Real.exp (π * |X|) * Real.exp (-(π * s (j + 2))) := by
      unfold gX
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : s (j + 2) - X ≤ |s (j + 2) - X| := le_abs_self _
      have h6 : -|s (j + 2) - X| ≤ |X| - s (j + 2) := by
        have := neg_abs_le X; have := le_abs_self X
        have h7 : |s (j + 2) - X| ≥ s (j + 2) - |X| := by
          have := abs_sub_abs_le_abs_sub (s (j + 2)) X
          have := le_abs_self (s (j + 2)); linarith [abs_nonneg X, le_abs_self (s (j + 2))]
        linarith
      nlinarith [Real.pi_pos]
    calc W j = ε (j + 2) ^ 2 * gX X (s (j + 2)) := rfl
      _ ≤ (1 / 8) ^ 2 * (Real.exp (π * |X|) * Real.exp (-(π * s (j + 2)))) :=
          mul_le_mul h4 h5 (gX_nonneg _ _) (by positivity)
      _ = 1 / 64 * Real.exp (π * |X|) * Real.exp (-(π * s (j + 2))) := by ring
  refine ⟨hsumm, ?_⟩
  have hA0nn : 0 ≤ A0 := by linarith
  set n1 : ℕ := ⌈A0⌉₊ with hn1
  have hn1A : A0 ≤ n1 := Nat.le_ceil A0
  have hn1B : (n1 : ℝ) < A0 + 1 := Nat.ceil_lt_add_one hA0nn
  have hn1pos : 1 ≤ n1 := by
    have : (1 : ℝ) ≤ n1 := le_trans hA hn1A
    exact_mod_cast this
  set m : ℕ := n1 - 1 with hm
  have hm1 : m + 1 = n1 := by omega
  have hsplit := hsumm.sum_add_tsum_nat_add m
  rw [← hsplit]
  -- block 1
  have hb1 : ∑ i ∈ Finset.range m, W i ≤ 3 / 8 * K * C1 * lam c := by
    have hpt : ∀ i ∈ Finset.range m, W i ≤ (C1 * lam c / 4 * (K * lam c)) * (((i + 2 : ℕ) : ℝ) ^ (-(1 / 3) : ℝ)) := by
      intro i hi
      have hi' : i < m := Finset.mem_range.mp hi
      set k : ℕ := i + 2 with hk2
      have hk2' : 2 ≤ k := by omega
      have hkr : (k : ℝ) ≤ kTip / 4 * c := by
        have : (k : ℝ) ≤ n1 := by exact_mod_cast (by omega : k ≤ n1)
        linarith
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have hk0 : (0 : ℝ) < k := by linarith
      obtain ⟨h0, h1, h2, -⟩ := hε k hk2'
      obtain ⟨hr1a, -⟩ := hr1 k hk1 hkr
      -- xj1 k ≤ K λ k^{-1/3}
      have hx : xj1Of D P c k ≤ K * lam c * ((k : ℝ) ^ (-(1 / 3) : ℝ)) := by
        have e : (k : ℝ) ^ (2 / 3 : ℝ) = (k : ℝ) ^ (-(1 / 3) : ℝ) * k := by
          rw [← Real.rpow_add_one hk0.ne']; norm_num
        rw [e] at hr1a
        have : (k : ℝ) * xj1Of D P c k ≤ (k : ℝ) * (K * lam c * (k : ℝ) ^ (-(1 / 3) : ℝ)) := by
          calc (k : ℝ) * xj1Of D P c k ≤ K * (lam c * ((k : ℝ) ^ (-(1 / 3) : ℝ) * k)) := hr1a
            _ = _ := by ring
        exact le_of_mul_le_mul_left this hk0
      have hε2' : ε k ^ 2 ≤ (C1 * lam c) * (xj1Of D P c k / 4) := by
        rw [sq]; exact mul_le_mul h1 h2 h0 (by have := mul_nonneg hC1 hlam0.le; exact this)
      calc W i = ε k ^ 2 * gX X (s k) := rfl
        _ ≤ ε k ^ 2 * 1 := mul_le_mul_of_nonneg_left (gX_le_one _ _) (sq_nonneg _)
        _ ≤ (C1 * lam c) * (xj1Of D P c k / 4) := by linarith
        _ ≤ (C1 * lam c) * ((K * lam c * ((k : ℝ) ^ (-(1 / 3) : ℝ))) / 4) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC1 hlam0.le)
            linarith
        _ = (C1 * lam c / 4 * (K * lam c)) * ((k : ℝ) ^ (-(1 / 3) : ℝ)) := by ring
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    have hsub : ∑ i ∈ Finset.range m, (((i + 2 : ℕ) : ℝ) ^ (-(1 / 3) : ℝ)) ≤
        ∑ k ∈ Finset.Icc 1 n1, ((k : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) := by
      have himg : ∑ i ∈ Finset.range m, (((i + 2 : ℕ) : ℝ) ^ (-(1 / 3) : ℝ)) =
          ∑ k ∈ (Finset.range m).image (fun i => i + 2), ((k : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) := by
        rw [Finset.sum_image (fun a _ b _ h => by omega)]
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      have := Finset.mem_range.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsum3 := sum_rpow_neg_third_le n1
    have hn1le : (n1 : ℝ) ≤ kTip / 4 * c := by linarith
    have hpow : (n1 : ℝ) ^ (2 / 3 : ℝ) ≤ (kTip / 4 * c) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hn1le (by norm_num)
    have hcoef : 0 ≤ C1 * lam c / 4 * (K * lam c) := by
      have : 0 ≤ K := by linarith
      positivity
    calc (C1 * lam c / 4 * (K * lam c)) * ∑ i ∈ Finset.range m, (((i + 2 : ℕ) : ℝ) ^ (-(1 / 3) : ℝ))
        ≤ (C1 * lam c / 4 * (K * lam c)) * (3 / 2 * (n1 : ℝ) ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hsub.trans hsum3) hcoef
      _ ≤ (C1 * lam c / 4 * (K * lam c)) * (3 / 2 * (kTip / 4 * c) ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hcoef
      _ = 3 / 8 * K * C1 * lam c * (lam c * (kTip / 4 * c) ^ (2 / 3 : ℝ)) := by ring
      _ ≤ 3 / 8 * K * C1 * lam c * 1 := by
          apply mul_le_mul_of_nonneg_left hlamA2
          have : 0 ≤ K := by linarith
          positivity
      _ = 3 / 8 * K * C1 * lam c := by ring
  -- block 2
  have hb2 : ∑' i : ℕ, W (i + m) ≤ Real.exp 1 * M ^ 2 * lam c := by
    set K0 : ℝ := (n1 : ℝ) + 1 with hK0
    have hK0A : A0 + 1 ≤ K0 := by linarith
    obtain ⟨hRS, hRSb⟩ := riemann_sum_le (χ := chiShOf D P c) (χ1 := xj1Of D P c) (c := c) (A0 := A0) (M := M) (K0 := K0) X
      hjet hpos hmono hA hM hc0 hK0A (fun a ha => (hr2 a ha).1) hratio hMc
    have hcast : ∀ i : ℕ, ((i + m + 2 : ℕ) : ℝ) = K0 + i := by
      intro i; rw [hK0]; push_cast
      have : (m : ℝ) + 1 = n1 := by exact_mod_cast hm1
      linarith
    have hpt : ∀ i : ℕ, W (i + m) ≤ (M / (16 * c)) * (xj1Of D P c (K0 + i) * gX X (chiShOf D P c (K0 + i))) := by
      intro i
      have hk : (i + m) + 2 = i + m + 2 := rfl
      have hkR : A0 ≤ K0 + i := by
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        linarith
      have hk2 : 2 ≤ i + m + 2 := by omega
      have hN2 : 2 * N < i + m + 2 := by
        have : ((2 * N : ℕ) : ℝ) < ((i + m + 2 : ℕ) : ℝ) := by
          rw [hcast i]; push_cast
          have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
          linarith
        exact_mod_cast this
      obtain ⟨h0, -, h2, -⟩ := hε (i + m + 2) hk2
      have hsk := hs (i + m + 2) hN2
      have hcastR := hcast i
      have hx1 : xj1Of D P c ((i + m + 2 : ℕ) : ℝ) = xj1Of D P c (K0 + i) := by rw [hcastR]
      have hxc : chiShOf D P c ((i + m + 2 : ℕ) : ℝ) = chiShOf D P c (K0 + i) := by rw [hcastR]
      have hxM : xj1Of D P c (K0 + i) ≤ M / c := (hr2 _ hkR).1
      have hxp : 0 < xj1Of D P c (K0 + i) := hpos _ (le_trans hA hkR)
      rw [hx1] at h2
      have he2 : ε (i + m + 2) ^ 2 ≤ (xj1Of D P c (K0 + i) / 4) ^ 2 := pow_le_pow_left₀ h0 h2 2
      show ε (i + m + 2) ^ 2 * gX X (s (i + m + 2)) ≤ _
      rw [hsk, hxc]
      have hg := gX_nonneg X (chiShOf D P c (K0 + i))
      calc ε (i + m + 2) ^ 2 * gX X (chiShOf D P c (K0 + i))
          ≤ (xj1Of D P c (K0 + i) / 4) ^ 2 * gX X (chiShOf D P c (K0 + i)) :=
            mul_le_mul_of_nonneg_right he2 hg
        _ = xj1Of D P c (K0 + i) * xj1Of D P c (K0 + i) / 16 * gX X (chiShOf D P c (K0 + i)) := by ring
        _ ≤ (M / c) * xj1Of D P c (K0 + i) / 16 * gX X (chiShOf D P c (K0 + i)) := by
            apply mul_le_mul_of_nonneg_right _ hg
            apply div_le_div_of_nonneg_right _ (by norm_num)
            exact mul_le_mul_of_nonneg_right hxM hxp.le
        _ = (M / (16 * c)) * (xj1Of D P c (K0 + i) * gX X (chiShOf D P c (K0 + i))) := by
            field_simp
    have hshift : Summable (fun i : ℕ => W (i + m)) := (summable_nat_add_iff m).mpr hsumm
    calc ∑' i : ℕ, W (i + m) ≤ ∑' i : ℕ, (M / (16 * c)) * (xj1Of D P c (K0 + i) * gX X (chiShOf D P c (K0 + i))) :=
          hshift.tsum_le_tsum hpt (hRS.mul_left _)
      _ = (M / (16 * c)) * ∑' i : ℕ, xj1Of D P c (K0 + i) * gX X (chiShOf D P c (K0 + i)) := tsum_mul_left
      _ ≤ (M / (16 * c)) * (M * Real.exp 1 * (2 / π)) :=
          mul_le_mul_of_nonneg_left hRSb (by positivity)
      _ = (Real.exp 1 * M ^ 2 / (8 * π)) * (1 / c) := by field_simp; ring
      _ ≤ (Real.exp 1 * M ^ 2) * lam c := by
          have hpi := Real.pi_pos
          have h8 : Real.exp 1 * M ^ 2 / (8 * π) ≤ Real.exp 1 * M ^ 2 := by
            rw [div_le_iff₀ (by positivity)]
            have : 0 ≤ Real.exp 1 * M ^ 2 := by positivity
            nlinarith [Real.pi_gt_three]
          calc (Real.exp 1 * M ^ 2 / (8 * π)) * (1 / c) ≤ (Real.exp 1 * M ^ 2) * (1 / c) :=
                mul_le_mul_of_nonneg_right h8 (by positivity)
            _ ≤ (Real.exp 1 * M ^ 2) * lam c := mul_le_mul_of_nonneg_left hclam (by positivity)
  linarith

/-- **The detuning sum**: `∑_{k ≥ 2} ε_k² e^{-π|s_k - X|} ≤ (3/8 K C_1 + e M²) λ`. -/
theorem detune_sum_le (P : CutoffParams) : ∃ K M : ℝ, 1 ≤ K ∧ 1 ≤ M ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ C1 : ℝ, 0 ≤ C1 → ∀ c : ℝ, c1 ≤ c → ∀ (ε s : ℕ → ℝ) (X : ℝ) (N : ℕ),
      (2 * N : ℝ) ≤ kTip / 4 * c - 1 →
      (∀ k : ℕ, 2 ≤ k → 0 ≤ ε k ∧ ε k ≤ C1 * lam c ∧ ε k ≤ xj1 P c k / 4 ∧ ε k ≤ 1 / 8) →
      (∀ k : ℕ, 2 * N < k → s k = chiSh P c k) →
      Summable (fun j : ℕ => Real.exp (-(π * s (j + 2)))) →
      Summable (fun j : ℕ => ε (j + 2) ^ 2 * gX X (s (j + 2))) ∧
        ∑' j : ℕ, ε (j + 2) ^ 2 * gX X (s (j + 2)) ≤ (3 / 8 * K * C1 + Real.exp 1 * M ^ 2) * lam c :=
  detune_sum_leOf virasoroOuterStripDatum P

end FormalResearch.ModularBootstrap.FiveTerm.UpperE2
