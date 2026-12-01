module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Mid

/-!
# FIVE-U package E6, step S8 (D2-D4): stitching the index ranges

Pure bookkeeping for a function `F : ℝ → ℝ` with `IntegrableOn F (Ioi (k₀ - 1/2))`: the cell remainder is
`cellF F k = F k - ∫_{k-1/2}^{k+1/2} F` (`= cellR x s k` for `F = realLogT x ∘ s`).  For naturals `j ≤ L`, `k₀ + L + 1 ≤ n`:

`2 (Σ_{k ∈ [k₀, n+L]} F k + Σ'_m F(n+L+1+m)) - 2 ∫_{Ioi (k₀-1/2)} F`
`  = 2 (Σ_{[k₀, n-L-1]} cellF + Σ_{m ∈ (j, L]} (cellF(n+m) + cellF(n-m)) + Σ'_m cellF(n+L+1+m))`
`    + (2 (F n + Σ_{m ≤ j} (F(n+m) + F(n-m))) - 2 ∫_{n-j-1/2}^{n+j+1/2} F)`

(`stitch_total`), the three blocks being the three outputs of `s3_chiTilde` and the left side of `hole_glue` with `M = j`.
Class: proved.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

/-- The cell remainder of `F`. -/
noncomputable def cellF (F : ℝ → ℝ) (k : ℝ) : ℝ := F k - ∫ t in (k - 1 / 2)..(k + 1 / 2), F t

lemma sum_pairs (G : ℕ → ℝ) (n : ℕ) : ∀ L : ℕ, L ≤ n →
    ∑ k ∈ Finset.Ico (n - L) (n + L + 1), G k = G n + ∑ m ∈ Finset.Icc 1 L, (G (n + m) + G (n - m)) := by
  intro L
  induction L with
  | zero => intro _; simp
  | succ L ih =>
    intro hL
    have h1 := ih (by omega)
    have e1 : ∑ k ∈ Finset.Ico (n - (L + 1)) (n + (L + 1) + 1), G k =
        G (n - (L + 1)) + (∑ k ∈ Finset.Ico (n - L) (n + L + 1), G k + G (n + L + 1)) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      have : n - (L + 1) + 1 = n - L := by omega
      rw [this]
      have : n + (L + 1) + 1 = (n + L + 1) + 1 := by omega
      rw [this, Finset.sum_Ico_succ_top (by omega)]
    rw [e1, h1, Finset.sum_Icc_succ_top (by omega)]
    have : n + (L + 1) = n + L + 1 := by omega
    rw [this]; ring

lemma cells_range {F : ℝ → ℝ} {a0 : ℝ} (hF : IntegrableOn F (Ici a0)) {a : ℝ} (ha : a0 ≤ a) (r : ℕ) :
    ∑ i ∈ Finset.range r, ∫ t in (a + i)..(a + i + 1), F t = ∫ t in a..(a + r), F t := by
  have hI : ∀ u v : ℝ, a0 ≤ u → a0 ≤ v → IntervalIntegrable F volume u v := fun u v hu hv => by
    have hsub : uIcc u v ⊆ Ici a0 := fun z (hz : z ∈ uIcc u v) => mem_Ici.mpr (le_trans (le_min hu hv) hz.1)
    exact (hF.mono_set hsub).intervalIntegrable
  have h := intervalIntegral.sum_integral_adjacent_intervals (f := F) (μ := volume) (a := fun i : ℕ => a + i) (n := r)
    (fun k _ => hI _ _ (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
      (by have : (0 : ℝ) ≤ k + 1 := by positivity
          push_cast; linarith))
  simpa [add_assoc] using h

/-- `Σ_{k ∈ [p, q]} ∫_{k-1/2}^{k+1/2} F = ∫_{p-1/2}^{q+1/2} F`. -/
lemma cells_Icc {F : ℝ → ℝ} {a0 : ℝ} (hF : IntegrableOn F (Ici a0)) {p q : ℕ} (hpq : p ≤ q + 1)
    (hp : a0 ≤ (p : ℝ) - 1 / 2) :
    ∑ k ∈ Finset.Icc p q, ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), F t =
      ∫ t in ((p : ℝ) - 1 / 2)..((q : ℝ) + 1 / 2), F t := by
  have h := cells_range hF hp (q + 1 - p)
  rw [show Finset.Icc p q = Finset.Ico p (q + 1) by ext; simp, Finset.sum_Ico_eq_sum_range]
  have e1 : ∀ i : ℕ, ∫ t in (((p + i : ℕ) : ℝ) - 1 / 2)..(((p + i : ℕ) : ℝ) + 1 / 2), F t =
      ∫ t in ((p : ℝ) - 1 / 2 + i)..((p : ℝ) - 1 / 2 + i + 1), F t := by
    intro i; push_cast
    congr 1 <;> [congr 1; ring_nf] <;> ring_nf
  simp only [e1]
  rw [h]
  have : (p : ℝ) - 1 / 2 + ((q + 1 - p : ℕ) : ℝ) = (q : ℝ) + 1 / 2 := by
    rw [Nat.cast_sub hpq]; push_cast; ring
  rw [this]

lemma cells_right {F : ℝ → ℝ} {a0 : ℝ} (hF : IntegrableOn F (Ici a0)) {n j L : ℕ} (hjL : j ≤ L)
    (hp : a0 ≤ (n : ℝ) + j + 1 / 2) :
    ∑ m ∈ Finset.Icc (j + 1) L, ∫ t in (((n : ℝ) + m) - 1 / 2)..(((n : ℝ) + m) + 1 / 2), F t =
      ∫ t in ((n : ℝ) + j + 1 / 2)..((n : ℝ) + L + 1 / 2), F t := by
  have h := cells_range hF hp (L - j)
  rw [show Finset.Icc (j + 1) L = Finset.Ico (j + 1) (L + 1) by ext; simp, Finset.sum_Ico_eq_sum_range]
  have e1 : ∀ i : ℕ, ∫ t in (((n : ℝ) + ((j + 1 + i : ℕ) : ℝ)) - 1 / 2)..(((n : ℝ) + ((j + 1 + i : ℕ) : ℝ)) + 1 / 2), F t =
      ∫ t in ((n : ℝ) + j + 1 / 2 + i)..((n : ℝ) + j + 1 / 2 + i + 1), F t := by
    intro i; push_cast
    congr 1 <;> [congr 1; ring_nf] <;> ring_nf
  have e2 : L + 1 - (j + 1) = L - j := by omega
  rw [e2]
  simp only [e1]
  rw [h]
  have : (n : ℝ) + j + 1 / 2 + ((L - j : ℕ) : ℝ) = (n : ℝ) + L + 1 / 2 := by
    rw [Nat.cast_sub hjL]; ring
  rw [this]

lemma cells_left {F : ℝ → ℝ} {a0 : ℝ} (hF : IntegrableOn F (Ici a0)) {n j L : ℕ} (hjL : j ≤ L)
    (hp : a0 ≤ (n : ℝ) - L - 1 / 2) :
    ∑ m ∈ Finset.Icc (j + 1) L, ∫ t in (((n : ℝ) - m) - 1 / 2)..(((n : ℝ) - m) + 1 / 2), F t =
      ∫ t in ((n : ℝ) - L - 1 / 2)..((n : ℝ) - j - 1 / 2), F t := by
  have h := cells_range hF hp (L - j)
  rw [show Finset.Icc (j + 1) L = Finset.Ico (j + 1) (L + 1) by ext; simp, Finset.sum_Ico_eq_sum_range]
  have e2 : L + 1 - (j + 1) = L - j := by omega
  rw [e2, ← Finset.sum_range_reflect]
  have e1 : ∀ i ∈ Finset.range (L - j), ∫ t in (((n : ℝ) - ((j + 1 + (L - j - 1 - i) : ℕ) : ℝ)) - 1 / 2)..
        (((n : ℝ) - ((j + 1 + (L - j - 1 - i) : ℕ) : ℝ)) + 1 / 2), F t =
      ∫ t in ((n : ℝ) - L - 1 / 2 + i)..((n : ℝ) - L - 1 / 2 + i + 1), F t := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have : ((j + 1 + (L - j - 1 - i) : ℕ) : ℝ) = (L : ℝ) - i := by
      have : j + 1 + (L - j - 1 - i) = L - i := by omega
      rw [this, Nat.cast_sub (by omega)]
    rw [this]
    congr 1 <;> [congr 1; ring_nf] <;> ring_nf
  rw [Finset.sum_congr rfl e1, h]
  have : (n : ℝ) - L - 1 / 2 + ((L - j : ℕ) : ℝ) = (n : ℝ) - j - 1 / 2 := by
    rw [Nat.cast_sub hjL]; ring
  rw [this]

lemma iUnion_Ioc_nat (a : ℝ) : (⋃ m : ℕ, Ioc (a + m) (a + m + 1)) = Ioi a := by
  ext x
  simp only [mem_iUnion, mem_Ioc, mem_Ioi]
  constructor
  · rintro ⟨m, h1, -⟩
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  · intro hx
    have hy : 0 < x - a := by linarith
    have hc : 0 < ⌈x - a⌉₊ := Nat.ceil_pos.mpr hy
    refine ⟨⌈x - a⌉₊ - 1, ?_, ?_⟩
    · have h1 : ((⌈x - a⌉₊ - 1 : ℕ) : ℝ) < x - a := Nat.lt_ceil.mp (by omega)
      linarith
    · have h2 : x - a ≤ ⌈x - a⌉₊ := Nat.le_ceil _
      have : ((⌈x - a⌉₊ - 1 : ℕ) : ℝ) + 1 = ⌈x - a⌉₊ := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      linarith

lemma cells_tail {F : ℝ → ℝ} {a0 : ℝ} (hF : IntegrableOn F (Ici a0)) {t0 : ℕ} (ht : a0 ≤ (t0 : ℝ) - 1 / 2) :
    HasSum (fun m : ℕ => ∫ t in (((t0 : ℝ) + m) - 1 / 2)..(((t0 : ℝ) + m) + 1 / 2), F t)
      (∫ t in Ioi ((t0 : ℝ) - 1 / 2), F t) := by
  set a : ℝ := (t0 : ℝ) - 1 / 2 with ha
  have hint : IntegrableOn F (⋃ m : ℕ, Ioc (a + m) (a + m + 1)) := by
    rw [iUnion_Ioc_nat]
    exact hF.mono_set (fun z (hz : a < z) => mem_Ici.mpr (le_trans ht hz.le))
  have h := hasSum_integral_iUnion (μ := volume) (f := F) (s := fun m : ℕ => Ioc (a + m) (a + m + 1))
    (fun m => measurableSet_Ioc) (by
      intro m m' hmm'
      simp only [Function.onFun]
      rw [Set.disjoint_left]
      intro x hx hx'
      rcases lt_or_gt_of_ne hmm' with hlt | hlt
      · have : ((m : ℝ) + 1 ≤ m') := by exact_mod_cast hlt
        linarith [hx.2, hx'.1]
      · have : ((m' : ℝ) + 1 ≤ m) := by exact_mod_cast hlt
        linarith [hx'.2, hx.1]) hint
  rw [iUnion_Ioc_nat] at h
  have e : (fun m : ℕ => ∫ t in (((t0 : ℝ) + m) - 1 / 2)..(((t0 : ℝ) + m) + 1 / 2), F t) =
      fun m : ℕ => ∫ t in Ioc (a + m) (a + m + 1), F t := by
    funext m
    rw [intervalIntegral.integral_of_le (by linarith)]
    have e1 : ((t0 : ℝ) + m) - 1 / 2 = a + m := by rw [ha]; ring
    have e2 : ((t0 : ℝ) + m) + 1 / 2 = a + m + 1 := by rw [ha]; ring
    rw [e1, e2]
  rw [e]
  exact h

lemma intInt_of_Ici {F : ℝ → ℝ} {a0 : ℝ} (hF : IntegrableOn F (Ici a0)) {u v : ℝ} (hu : a0 ≤ u) (hv : a0 ≤ v) :
    IntervalIntegrable F volume u v := by
  have hsub : uIcc u v ⊆ Ici a0 := fun z (hz : z ∈ uIcc u v) => mem_Ici.mpr (le_trans (le_min hu hv) hz.1)
  exact (hF.mono_set hsub).intervalIntegrable

theorem stitch_total {F : ℝ → ℝ} {k0 n j L : ℕ} (hF : IntegrableOn F (Ici ((k0 : ℝ) - 1 / 2)))
    (hj : j ≤ L) (hk : k0 + L + 1 ≤ n)
    (hFs : Summable fun m : ℕ => F (((n + L + 1 : ℕ) : ℝ) + m)) :
    2 * (∑ k ∈ Finset.Icc k0 (n + L), F (k : ℝ) + ∑' m : ℕ, F (((n + L + 1 : ℕ) : ℝ) + m)) -
        2 * ∫ t in Ioi ((k0 : ℝ) - 1 / 2), F t =
      2 * (∑ k ∈ Finset.Icc k0 (n - L - 1), cellF F (k : ℝ) +
          ∑ m ∈ Finset.Icc (j + 1) L, (cellF F ((n : ℝ) + m) + cellF F ((n : ℝ) - m)) +
          ∑' m : ℕ, cellF F (((n + L + 1 : ℕ) : ℝ) + m)) +
        (2 * (F (n : ℝ) + ∑ m ∈ Finset.Icc 1 j, (F ((n : ℝ) + m) + F ((n : ℝ) - m))) -
          2 * ∫ t in ((n : ℝ) - j - 1 / 2)..((n : ℝ) + j + 1 / 2), F t) := by
  set a0 : ℝ := (k0 : ℝ) - 1 / 2 with ha0
  have hn : (k0 : ℝ) + L + 1 ≤ n := by exact_mod_cast hk
  have hLn : L ≤ n := by omega
  have hjn : (j : ℝ) ≤ L := by exact_mod_cast hj
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hk00 : (0 : ℝ) ≤ k0 := Nat.cast_nonneg k0
  -- finite sums
  have hsplit : ∑ k ∈ Finset.Icc k0 (n + L), F (k : ℝ) =
      ∑ k ∈ Finset.Icc k0 (n - L - 1), F (k : ℝ) + (F (n : ℝ) +
        (∑ m ∈ Finset.Icc 1 j, (F ((n : ℝ) + m) + F ((n : ℝ) - m)) +
          ∑ m ∈ Finset.Icc (j + 1) L, (F ((n : ℝ) + m) + F ((n : ℝ) - m)))) := by
    have e1 : Finset.Icc k0 (n + L) = Finset.Ico k0 (n + L + 1) := by ext; simp
    have e2 : Finset.Icc k0 (n - L - 1) = Finset.Ico k0 (n - L) := by ext; simp; omega
    rw [e1, e2, ← Finset.sum_Ico_consecutive _ (show k0 ≤ n - L by omega) (show n - L ≤ n + L + 1 by omega)]
    have hp := sum_pairs (fun k : ℕ => F (k : ℝ)) n L hLn
    rw [hp]
    have e3 : ∑ m ∈ Finset.Icc 1 L, (F (((n + m : ℕ) : ℝ)) + F (((n - m : ℕ) : ℝ))) =
        ∑ m ∈ Finset.Icc 1 L, (F ((n : ℝ) + m) + F ((n : ℝ) - m)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' : m ≤ L := (Finset.mem_Icc.mp hm).2
      rw [Nat.cast_add, Nat.cast_sub (by omega)]
    rw [e3]
    have e4 : ∑ m ∈ Finset.Icc 1 L, (F ((n : ℝ) + m) + F ((n : ℝ) - m)) =
        ∑ m ∈ Finset.Icc 1 j, (F ((n : ℝ) + m) + F ((n : ℝ) - m)) +
          ∑ m ∈ Finset.Icc (j + 1) L, (F ((n : ℝ) + m) + F ((n : ℝ) - m)) := by
      rw [show Finset.Icc 1 L = Finset.Ico 1 (L + 1) by ext; simp,
        show Finset.Icc 1 j = Finset.Ico 1 (j + 1) by ext; simp,
        show Finset.Icc (j + 1) L = Finset.Ico (j + 1) (L + 1) by ext; simp,
        Finset.sum_Ico_consecutive _ (show 1 ≤ j + 1 by omega) (show j + 1 ≤ L + 1 by omega)]
    rw [e4]
  -- integrals
  have hA := cells_Icc hF (p := k0) (q := n - L - 1) (by omega) (le_refl a0)
  have hAup : (((n - L - 1 : ℕ) : ℝ)) + 1 / 2 = (n : ℝ) - L - 1 / 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [hAup] at hA
  have hR := cells_right hF (n := n) (j := j) (L := L) hj (by linarith)
  have hLf := cells_left hF (n := n) (j := j) (L := L) hj (by linarith)
  have hT := cells_tail hF (t0 := n + L + 1) (by push_cast; linarith)
  have hTe : ((n + L + 1 : ℕ) : ℝ) - 1 / 2 = (n : ℝ) + L + 1 / 2 := by push_cast; ring
  rw [hTe] at hT
  have hint := fun u v (hu : a0 ≤ u) (hv : a0 ≤ v) => intInt_of_Ici hF hu hv
  have hI1 := intervalIntegral.integral_add_adjacent_intervals
    (hint a0 ((n : ℝ) - L - 1 / 2) le_rfl (by linarith)) (hint ((n : ℝ) - L - 1 / 2) ((n : ℝ) - j - 1 / 2) (by linarith) (by linarith))
  have hI2 := intervalIntegral.integral_add_adjacent_intervals
    (hint a0 ((n : ℝ) - j - 1 / 2) le_rfl (by linarith)) (hint ((n : ℝ) - j - 1 / 2) ((n : ℝ) + j + 1 / 2) (by linarith) (by linarith))
  have hI3 := intervalIntegral.integral_add_adjacent_intervals
    (hint a0 ((n : ℝ) + j + 1 / 2) le_rfl (by linarith)) (hint ((n : ℝ) + j + 1 / 2) ((n : ℝ) + L + 1 / 2) (by linarith) (by linarith))
  have hIoi : ∫ t in Ioi a0, F t = (∫ t in a0..((n : ℝ) + L + 1 / 2), F t) + ∫ t in Ioi ((n : ℝ) + L + 1 / 2), F t := by
    have hle : a0 ≤ (n : ℝ) + L + 1 / 2 := by linarith
    rw [intervalIntegral.integral_of_le hle, ← Ioc_union_Ioi_eq_Ioi hle,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi]
    · exact (hF.mono_set (fun z (hz : z ∈ Ioc a0 _) => mem_Ici.mpr hz.1.le))
    · exact hF.mono_set (fun z (hz : (n : ℝ) + L + 1 / 2 < z) => mem_Ici.mpr (by linarith))
  -- cell sums
  have hcA : ∑ k ∈ Finset.Icc k0 (n - L - 1), cellF F (k : ℝ) =
      ∑ k ∈ Finset.Icc k0 (n - L - 1), F (k : ℝ) - ∫ t in a0..((n : ℝ) - L - 1 / 2), F t := by
    rw [← hA, ← Finset.sum_sub_distrib]; rfl
  have hcP : ∑ m ∈ Finset.Icc (j + 1) L, (cellF F ((n : ℝ) + m) + cellF F ((n : ℝ) - m)) =
      ∑ m ∈ Finset.Icc (j + 1) L, (F ((n : ℝ) + m) + F ((n : ℝ) - m)) -
        ((∫ t in ((n : ℝ) + j + 1 / 2)..((n : ℝ) + L + 1 / 2), F t) +
          ∫ t in ((n : ℝ) - L - 1 / 2)..((n : ℝ) - j - 1 / 2), F t) := by
    rw [← hR, ← hLf, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold cellF; ring
  have hcT : ∑' m : ℕ, cellF F (((n + L + 1 : ℕ) : ℝ) + m) =
      ∑' m : ℕ, F (((n + L + 1 : ℕ) : ℝ) + m) - ∫ t in Ioi ((n : ℝ) + L + 1 / 2), F t := by
    rw [← hT.tsum_eq, ← hFs.tsum_sub hT.summable]
    rfl
  rw [hsplit, hcA, hcP, hcT, hIoi]
  have e5 : (∫ t in a0..((n : ℝ) + L + 1 / 2), F t) =
      (∫ t in a0..((n : ℝ) - L - 1 / 2), F t) + (∫ t in ((n : ℝ) - L - 1 / 2)..((n : ℝ) - j - 1 / 2), F t) +
        (∫ t in ((n : ℝ) - j - 1 / 2)..((n : ℝ) + j + 1 / 2), F t) +
        ∫ t in ((n : ℝ) + j + 1 / 2)..((n : ℝ) + L + 1 / 2), F t := by
    rw [← hI3, ← hI2, ← hI1]
  rw [e5]
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.sum_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_pairs

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.cells_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cells_tail

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.stitch_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stitch_total

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
