module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Stitch
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6S3
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6LogSumm

/-!
# FIVE-U package E6, step S8 (D2-D4): the stitched sum for `χ̃`

`stitch_chiTilde`: with `F t = log |T_{χ̃_t}(x)|`, `L = (n-1)/2`, `1 ≤ j ≤ L` and `k₀ + L + 1 ≤ n`, the three blocks of `s3_chiTilde`
(`k₀ … n-L-1`, the pairs `n ± m`, `j < m ≤ L`, and the tail `k ≥ n+L+1`) glue to

`|2 (Σ_{k ∈ [k₀, n+L]} F k + Σ'_m F(n+L+1+m)) - 2 ∫_{Ioi (k₀-1/2)} F - (2 (F n + Σ_{m ≤ j} (F(n+m) + F(n-m))) - 2 ∫_{n-j-1/2}^{n+j+1/2} F)|`
`  ≤ 2K/(k₀-1) + 2K (1/j + (1+log n)/n + n σ² + σ) + 2K/n`,  `σ = χ̃'(n)`,

so that the hole block is exactly the left side of `hole_glue` with `M = j`.  Class: proved.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap.Upper.Comb UpperDesign

theorem stitch_chiTildeOf (D : OuterStrip.OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ K amin c1 : ℝ, 0 ≤ K ∧ 1 ≤ amin ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar < x → ∀ n : ℕ, 6 ≤ n → 2 * amin ≤ n →
      UpperE1.chiTildeOf D P c ((n : ℝ) - 1 / 2) ≤ x → x ≤ UpperE1.chiTildeOf D P c ((n : ℝ) + 1 / 2) →
      ∀ j k0 : ℕ, 1 ≤ j → j ≤ (n - 1) / 2 → 2 ≤ k0 → k0 + (n - 1) / 2 + 1 ≤ n →
      IntegrableOn (fun t : ℝ => realLogT x (UpperE1.chiTildeOf D P c t)) (Ici ((k0 : ℝ) - 1 / 2)) →
      |2 * (∑ k ∈ Finset.Icc k0 (n + (n - 1) / 2), realLogT x (UpperE1.chiTildeOf D P c (k : ℝ)) +
            ∑' m : ℕ, realLogT x (UpperE1.chiTildeOf D P c (((n + (n - 1) / 2 + 1 : ℕ) : ℝ) + m))) -
          2 * (∫ t in Ioi ((k0 : ℝ) - 1 / 2), realLogT x (UpperE1.chiTildeOf D P c t)) -
        (2 * (realLogT x (UpperE1.chiTildeOf D P c (n : ℝ)) +
              ∑ m ∈ Finset.Icc 1 j, (realLogT x (UpperE1.chiTildeOf D P c ((n : ℝ) + m)) + realLogT x (UpperE1.chiTildeOf D P c ((n : ℝ) - m)))) -
            2 * ∫ t in ((n : ℝ) - j - 1 / 2)..((n : ℝ) + j + 1 / 2), realLogT x (UpperE1.chiTildeOf D P c t))| ≤
        2 * (K / ((k0 : ℝ) - 1)) +
          2 * (K * (1 / (j : ℝ) + (1 + Real.log n) / n + n * deriv (UpperE1.chiTildeOf D P c) n ^ 2 + deriv (UpperE1.chiTildeOf D P c) n)) +
          2 * (K / n) := by
  obtain ⟨K, amin, c1, hK, ha, hc1, hs3⟩ := s3_chiTildeOf D P hν
  refine ⟨K, amin, c1, hK, ha, hc1, fun c hc x hx n hn hna hx1 hx2 j k0 hj hjL hk0 hk hF => ?_⟩
  obtain ⟨hb1, ⟨hsT, hb2⟩, hb3⟩ := hs3 c hc x hx n hn hna hx1 hx2
  have hb1' := hb1 j hj hjL
  have hb3' := hb3 k0 hk0
  set L : ℕ := (n - 1) / 2 with hL
  have hc0 : 0 < c := by linarith
  set F : ℝ → ℝ := fun t => realLogT x (UpperE1.chiTildeOf D P c t) with hFdef
  have hFs : Summable fun m : ℕ => F (((n + L + 1 : ℕ) : ℝ) + m) := by
    have := (summable_nat_add_iff (n + L - 1)).mpr (summable_realLogT_chiTildeOf D P hc0 (x := x) (by linarith [xiStar_pos]))
    refine this.congr fun m => ?_
    simp only [hFdef]
    congr 2
    have : m + (n + L - 1) + 2 = n + L + 1 + m := by omega
    rw [this]; push_cast; ring
  have h := stitch_total (F := F) (k0 := k0) (n := n) (j := j) (L := L) hF hjL hk hFs
  have e1 : ∀ k : ℕ, cellF F (k : ℝ) = cellR x (UpperE1.chiTildeOf D P c) (k : ℝ) := fun k => rfl
  have e2 : ∀ k : ℝ, cellF F k = cellR x (UpperE1.chiTildeOf D P c) k := fun k => rfl
  simp only [e2] at h
  have e3 : ∑' m : ℕ, cellR x (UpperE1.chiTildeOf D P c) (((n + L + 1 : ℕ) : ℝ) + m) =
      ∑' m : ℕ, cellR x (UpperE1.chiTildeOf D P c) (((n + (n - 1) / 2 + 1 : ℕ) : ℝ) + m) := rfl
  have hmid : |∑ m ∈ Finset.Icc (j + 1) L, (cellR x (UpperE1.chiTildeOf D P c) ((n : ℝ) + m) + cellR x (UpperE1.chiTildeOf D P c) ((n : ℝ) - m))| ≤
      K * (1 / (j : ℝ) + (1 + Real.log n) / n + n * deriv (UpperE1.chiTildeOf D P c) n ^ 2 + deriv (UpperE1.chiTildeOf D P c) n) := hb1'
  have hleft : |∑ k ∈ Finset.Icc k0 (n - L - 1), cellR x (UpperE1.chiTildeOf D P c) (k : ℝ)| ≤ K / ((k0 : ℝ) - 1) := by
    have : n - (n - 1) / 2 - 1 = n - L - 1 := by omega
    rw [this] at hb3'; exact hb3'
  have h' : 2 * (∑ k ∈ Finset.Icc k0 (n + L), F (k : ℝ) + ∑' m : ℕ, F (((n + L + 1 : ℕ) : ℝ) + m)) -
        2 * (∫ t in Ioi ((k0 : ℝ) - 1 / 2), F t) -
      (2 * (F (n : ℝ) + ∑ m ∈ Finset.Icc 1 j, (F ((n : ℝ) + m) + F ((n : ℝ) - m))) -
          2 * ∫ t in ((n : ℝ) - j - 1 / 2)..((n : ℝ) + j + 1 / 2), F t) =
      2 * (∑ k ∈ Finset.Icc k0 (n - L - 1), cellR x (UpperE1.chiTildeOf D P c) (k : ℝ) +
          ∑ m ∈ Finset.Icc (j + 1) L, (cellR x (UpperE1.chiTildeOf D P c) ((n : ℝ) + m) + cellR x (UpperE1.chiTildeOf D P c) ((n : ℝ) - m)) +
          ∑' m : ℕ, cellR x (UpperE1.chiTildeOf D P c) (((n + L + 1 : ℕ) : ℝ) + m)) := by
    linarith only [h]
  rw [h']
  have hsum := abs_add_three (∑ k ∈ Finset.Icc k0 (n - L - 1), cellR x (UpperE1.chiTildeOf D P c) (k : ℝ))
    (∑ m ∈ Finset.Icc (j + 1) L, (cellR x (UpperE1.chiTildeOf D P c) ((n : ℝ) + m) + cellR x (UpperE1.chiTildeOf D P c) ((n : ℝ) - m)))
    (∑' m : ℕ, cellR x (UpperE1.chiTildeOf D P c) (((n + L + 1 : ℕ) : ℝ) + m))
  rw [abs_mul, abs_two]
  have hb2' : |∑' m : ℕ, cellR x (UpperE1.chiTildeOf D P c) (((n + L + 1 : ℕ) : ℝ) + m)| ≤ K / n := hb2
  have := add_le_add (add_le_add hleft hmid) hb2'
  nlinarith only [hsum, this]

theorem stitch_chiTilde (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ K amin c1 : ℝ, 0 ≤ K ∧ 1 ≤ amin ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar < x → ∀ n : ℕ, 6 ≤ n → 2 * amin ≤ n →
      chiTilde P c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTilde P c ((n : ℝ) + 1 / 2) →
      ∀ j k0 : ℕ, 1 ≤ j → j ≤ (n - 1) / 2 → 2 ≤ k0 → k0 + (n - 1) / 2 + 1 ≤ n →
      IntegrableOn (fun t : ℝ => realLogT x (chiTilde P c t)) (Ici ((k0 : ℝ) - 1 / 2)) →
      |2 * (∑ k ∈ Finset.Icc k0 (n + (n - 1) / 2), realLogT x (chiTilde P c (k : ℝ)) +
            ∑' m : ℕ, realLogT x (chiTilde P c (((n + (n - 1) / 2 + 1 : ℕ) : ℝ) + m))) -
          2 * (∫ t in Ioi ((k0 : ℝ) - 1 / 2), realLogT x (chiTilde P c t)) -
        (2 * (realLogT x (chiTilde P c (n : ℝ)) +
              ∑ m ∈ Finset.Icc 1 j, (realLogT x (chiTilde P c ((n : ℝ) + m)) + realLogT x (chiTilde P c ((n : ℝ) - m)))) -
            2 * ∫ t in ((n : ℝ) - j - 1 / 2)..((n : ℝ) + j + 1 / 2), realLogT x (chiTilde P c t))| ≤
        2 * (K / ((k0 : ℝ) - 1)) +
          2 * (K * (1 / (j : ℝ) + (1 + Real.log n) / n + n * deriv (chiTilde P c) n ^ 2 + deriv (chiTilde P c) n)) +
          2 * (K / n) := by
  obtain ⟨K, amin, c1, hK, ha, hc1, h⟩ := stitch_chiTildeOf OuterStrip.virasoroOuterTipDatum P hν
  refine ⟨K, amin, c1, hK, ha, hc1, fun c hc x hx n hn hna hx1 hx2 j k0 hj hjL hk0 hk hF => ?_⟩
  have hfun := chiTildeOf_virasoro_fun P (show 0 < c by linarith)
  simpa only [hfun] using h c hc x hx n hn hna (by simpa only [hfun] using hx1) (by simpa only [hfun] using hx2)
    j k0 hj hjL hk0 hk (by simpa only [hfun] using hF)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.stitch_chiTilde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stitch_chiTilde

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
