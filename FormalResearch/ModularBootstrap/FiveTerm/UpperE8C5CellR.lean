module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Defect
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Alg

/-!
# FIVE-U package E8, part 92: the factorisation of `Π_n(0)` with the defect remainder (step C5.3 (3))

`pi0_factor`: for `2 ≤ n ≤ 2N` and displacements `|a_k - u_k| ≤ D k^{-2/3}` (`k ≥ 2`; `u_k = a_k` for `k ≤ N` holds by definition
of `uSite`): `Π_n(0) = ((a_n - u_n)² + ε_n²) · (∏_{k ∈ [2,2N]∖{n}} (1 + ε_k²/(a_n - a_k)²) (1+R))/(a_1 - a_n)` with
`|R| ≤ 2 S`, `S = 5 D N^{-1/3}(5 + log 2N) + 40 D²`, provided `S ≤ 1`.  Class: proved.
-/

@[expose] public section

open Finset
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.Special

theorem pi0_factorOf (D : OuterStrip.UpperDatum) (P : UpperParams) (c : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (hnN : n ≤ 2 * Nsplit P.toCutoffParams c) {K : ℝ} (hK : 0 ≤ K) (hN : 1 ≤ Nsplit P.toCutoffParams c)
    (hdisp : ∀ k : ℕ, 2 ≤ k →
      |airyZero k - uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤ K * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hS : 5 * K * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) * (5 + Real.log (2 * Nsplit P.toCutoffParams c)) +
      40 * K ^ 2 ≤ 1) :
    ∃ R : ℝ, Pi0Of D P c n = ((airyZero n - uSiteOf D.toOuterTipDatum P.toCutoffParams c n) ^ 2 + epsUOf D P c n ^ 2) *
        ((∏ k ∈ (Icc 2 (2 * Nsplit P.toCutoffParams c)).erase n,
          (1 + epsUOf D P c k ^ 2 / (airyZero n - airyZero k) ^ 2)) * (1 + R)) /
        (airyZero 1 - airyZero n) ∧
      |R| ≤ 2 * (5 * K * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
        (5 + Real.log (2 * Nsplit P.toCutoffParams c)) + 40 * K ^ 2) := by
  have hL : ∀ k : ℕ, 2 * Nsplit P.toCutoffParams c < k → epsUOf D P c k = 0 := fun k hk => by
    have h : ¬ (2 ≤ k ∧ k ≤ 2 * Nsplit P.toCutoffParams c) := by omega
    simp only [epsUOf, h, ite_false]
  obtain ⟨hsum, hle⟩ := defect_sum_le (u := uSiteOf D.toOuterTipDatum P.toCutoffParams c) hK hN hn hnN
    (fun k _ hk => by simp only [uSiteOf, hk, ite_true])
    (fun k hk => hdisp k (by omega))
  obtain ⟨R, hR, hR'⟩ := pi0_splitOf D P c hn hL hsum hle
  refine ⟨R, hR, hR'.trans ?_⟩
  set S : ℝ := 5 * K * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
    (5 + Real.log (2 * Nsplit P.toCutoffParams c)) + 40 * K ^ 2 with hSdef
  have hS0 : 0 ≤ S := le_trans (tsum_nonneg fun k => defectTerm_nonneg _ _ _) hle
  have h := Real.abs_exp_sub_one_le (x := S) (by rw [abs_of_nonneg hS0]; exact hS)
  rw [abs_of_nonneg hS0] at h
  have := le_abs_self (Real.exp S - 1)
  linarith only [h, this]

theorem pi0_factor (P : UpperParams) (c : ℝ) {n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ 2 * Nsplit P.toCutoffParams c)
    {D : ℝ} (hD : 0 ≤ D) (hN : 1 ≤ Nsplit P.toCutoffParams c)
    (hdisp : ∀ k : ℕ, 2 ≤ k →
      |airyZero k - uSite P.toCutoffParams c k| ≤ D * (k : ℝ) ^ (-(2 / 3) : ℝ))
    (hS : 5 * D * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) * (5 + Real.log (2 * Nsplit P.toCutoffParams c)) +
      40 * D ^ 2 ≤ 1) :
    ∃ R : ℝ, Pi0 P c n = ((airyZero n - uSite P.toCutoffParams c n) ^ 2 + epsU P c n ^ 2) *
        ((∏ k ∈ (Icc 2 (2 * Nsplit P.toCutoffParams c)).erase n,
          (1 + epsU P c k ^ 2 / (airyZero n - airyZero k) ^ 2)) * (1 + R)) /
        (airyZero 1 - airyZero n) ∧
      |R| ≤ 2 * (5 * D * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
        (5 + Real.log (2 * Nsplit P.toCutoffParams c)) + 40 * D ^ 2) := by
  have hL : ∀ k : ℕ, 2 * Nsplit P.toCutoffParams c < k → epsU P c k = 0 := fun k hk => by
    have h : ¬ (2 ≤ k ∧ k ≤ 2 * Nsplit P.toCutoffParams c) := by omega
    simp only [epsU, h, ite_false]
  obtain ⟨hsum, hle⟩ := defect_sum_le (u := uSite P.toCutoffParams c) hD hN hn hnN
    (fun k _ hk => by simp only [uSite, hk, ite_true])
    (fun k hk => hdisp k (by omega))
  obtain ⟨R, hR, hR'⟩ := pi0_split P c hn hL hsum hle
  refine ⟨R, hR, hR'.trans ?_⟩
  set S : ℝ := 5 * D * (Nsplit P.toCutoffParams c : ℝ) ^ (-(1 / 3) : ℝ) *
    (5 + Real.log (2 * Nsplit P.toCutoffParams c)) + 40 * D ^ 2 with hSdef
  have hS0 : 0 ≤ S := le_trans (tsum_nonneg fun k => defectTerm_nonneg _ _ _) hle
  have h := Real.abs_exp_sub_one_le (x := S) (by rw [abs_of_nonneg hS0]; exact hS)
  rw [abs_of_nonneg hS0] at h
  have := le_abs_self (Real.exp S - 1)
  linarith only [h, this]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.pi0_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pi0_factor

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
