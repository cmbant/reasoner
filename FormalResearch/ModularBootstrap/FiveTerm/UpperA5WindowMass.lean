module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Cl7
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Sum

/-! The total zero-detuning mass in the finite Airy window. -/

@[expose] public section

open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowMass

open UpperDesign UpperE8 FormalResearch.Special
open FormalResearch.ModularBootstrap.Upper.Window

/-- A crude local sample bound suffices for freezing the smooth factors.
At every site through the split the position defect vanishes exactly. -/
theorem window_samples_mass_bound :
    UniformEst fun _ C P c _ =>
      ∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c), Pi0 P c n ≤ C * c ^ (-(1 / 3) : ℝ) := by
  obtain ⟨r, hr, hS⟩ := site_data
  obtain ⟨C0, hC0, hZ⟩ := deltaWKB_le_exists
  refine ⟨r, hr, fun rs hrs hrsr => ?_⟩
  obtain ⟨R, hR, hS⟩ := hS rs hrs hrsr
  refine ⟨R, hR, fun P0 hP0 => ?_⟩
  obtain ⟨Cs, hCs, hS⟩ := hS P0 hP0
  have hCs0 : 0 ≤ Cs := zero_le_one.trans hCs
  let Kr := (2 : ℝ) ^ (2 / 3 : ℝ) * (P0.ν0 / kTip) ^ (2 / 3 : ℝ)
  let CH := Cs * Kr + C0 + (Cs * Kr + 1)
  have hkt := kTip_pos
  have hν := P0.ν0_pos
  have hCH : 0 < CH := by dsimp only [CH, Kr]; positivity
  obtain ⟨CT, hCT, hTT⟩ := airyProdTailExcept_le_unif 1 hCH
  let A := CT * Cs * (10 / 9)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let B := 3 * A * kTip ^ (-(2 / 3) : ℝ) * P0.ν0 ^ (1 / 3 : ℝ)
  refine ⟨max 1 B, le_max_left _ _, fun P hP hPR D hD => ?_⟩
  obtain ⟨c₁, hS⟩ := hS P hP hPR D hD
  refine ⟨max c₁ 1, fun c hc d hd => ?_⟩
  have hc0 : 0 < c := zero_lt_one.trans_le ((le_max_right _ _).trans hc)
  have hLam := lam_pos' hc0
  obtain ⟨hδ, hε⟩ := hS c ((le_max_left _ _).trans hc) d hd
  let N := Nsplit P.toCutoffParams c
  have hT : ∀ n : ℕ, 2 ≤ n →
      ∀ T : ℝ, airyProdTailExcept 1 n (uSite P.toCutoffParams c) (epsU P c) (airyZero n : ℂ) = (T : ℂ) →
        T ≤ CT := by
    intro n hn T hTn
    exact hTT _ _ (by
      dsimp only [CH, Kr]
      rw [← hP]
      exact sites_unif P hc0 hCs0 hC0.le hZ hδ hε) n (by omega) T hTn
  have hpoint (n : ℕ) (hn : n ∈ Finset.Icc 2 N) : Pi0 P c n ≤ A * lam c * (n : ℝ) ^ (-(2 / 3) : ℝ) := by
    obtain ⟨hn2, hnN⟩ := Finset.mem_Icc.mp hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hg : 0 < airyZero 1 - airyZero n :=
      sub_pos.mpr (airyZero_lt_of_lt le_rfl (by omega))
    have he : uSite P.toCutoffParams c n = airyZero n := by
      unfold uSite
      exact ite_eq_left hnN
    have hlow := g_ge hn2
    have hquo : 0 < 9 / 10 * (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
    simpa only [he, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] using
      (calc
        Pi0 P c n ≤ CT * ((airyZero n - uSite P.toCutoffParams c n) ^ 2 + epsU P c n ^ 2) /
            (airyZero 1 - airyZero n) := pi0_le P c hT hn2
        _ ≤ CT * (Cs * lam c) / (9 / 10 * (n : ℝ) ^ (2 / 3 : ℝ)) := by
          rw [he, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
          exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hε n hn2) hCT.le) hg.le).trans
            (div_le_div_of_nonneg_left (by positivity) hquo hlow)
        _ = _ := by
          rw [Real.rpow_neg hn0.le]
          dsimp only [A]
          field_simp)
  have hpow : (N : ℝ) ^ (1 / 3 : ℝ) ≤ P0.ν0 ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ) := by
    have hN : (N : ℝ) ≤ P0.ν0 * c := by
      rw [← hP]
      exact Nat.floor_le (by have := P.ν0_pos; positivity)
    rw [← Real.mul_rpow hν.le hc0.le]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hN (by norm_num)
  have hsum : ∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (-(2 / 3) : ℝ) ≤ 3 * (N : ℝ) ^ (1 / 3 : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by norm_num : (1 : ℕ) ≤ 2))
      (fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans (UpperE1.sum_rpow_neg_two_thirds_le N)
  calc
    _ ≤ ∑ n ∈ Finset.Icc 2 N, A * lam c * (n : ℝ) ^ (-(2 / 3) : ℝ) := Finset.sum_le_sum hpoint
    _ ≤ A * lam c * (3 * (P0.ν0 ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ))) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))) (by positivity)
    _ = B * c ^ (-(1 / 3) : ℝ) := by
      have hlam : lam c = kTip ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ) :=
        Real.mul_rpow hkt.le hc0.le
      have hp : c ^ (-(2 / 3) : ℝ) * c ^ (1 / 3 : ℝ) = c ^ (-(1 / 3) : ℝ) := by
        rw [← Real.rpow_add hc0]
        norm_num
      rw [hlam, ← hp]
      dsimp only [B]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hc0.le _)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowMass.window_samples_mass_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_samples_mass_bound

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowMass
