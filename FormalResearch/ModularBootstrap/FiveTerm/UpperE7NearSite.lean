module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Wpt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4AiryPt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Factor

/-!
# FIVE-U package E7, part 46: the near-site upper bound for `W_D^tip` (E7.9b)

The upper analogue of A4's point factorisation (`UpperA4Wpt.wtip_pt_factor`): at a real point `-v` of the Airy cell of `a_n`
(`n ≥ 2`), off the zero `a_n`,
`‖W_D^tip(-v; d)‖ ≤ K e^{4B + S} n^{-1/3} ((v - |a_n|)² + ε_n²)`  (`wtip_near_site`),
where `B` bounds `∑_{k ≠ n} ε_k²/(a_n - a_k)²` and `S` the point displacement sum (`pt_defect_le`).
Ingredients: `W` is real on the real axis (`wtip_pt_real`, the complex form of `wtip_pt_factor`); the cell
`Ai(-v)² ≤ K n^{1/3} (v - |a_n|)²` (`airyAi_sq_le_cell`, mean value with `Ai'(-w)² ≤ K √w`); the prefactor
`(v - |a_1| - d)/(v - |a_1|)² ≤ 5 n^{-2/3}` (`pref_le`); the comb `∏_{k ≠ n} ≤ e^{4B}` (`comb_erase_le`, `cell_half`).
Class: proved.
-/

@[expose] public section

open Complex Filter Topology Set Finset
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.Upper.Window FormalResearch.Special UpperE8 UpperDesign
open FormalResearch.ModularBootstrap.FiveTerm.UpperA4Wpt

/-- `W_D^tip` is real at a real point off the Airy zeros: the complex form of `wtip_pt_factor`. -/
theorem wtip_pt_real (P : UpperParams) (c d : ℝ) {v : ℝ} (hv : ∀ k : ℕ, 1 ≤ k → -v ≠ airyZero k) {L : ℕ}
    (hL : ∀ k : ℕ, L < k → epsU P c k = 0) {S : ℝ}
    (hsum : Summable (defectPt (uSite P.toCutoffParams c) (-v)))
    (hS : ∑' k, defectPt (uSite P.toCutoffParams c) (-v) k ≤ S) :
    ∃ R : ℝ, Wtip P c d ((-v : ℝ) : ℂ) =
        ((airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) *
          ((∏ k ∈ Finset.Icc 2 L, (1 + epsU P c k ^ 2 / (-v - airyZero k) ^ 2)) * (1 + R)) : ℝ) : ℂ) ∧
      |R| ≤ Real.exp S - 1 ∧ 0 ≤ (∏ k ∈ Finset.Icc 2 L, (1 + epsU P c k ^ 2 / (-v - airyZero k) ^ 2)) * (1 + R) := by
  have hH := wtip_tail_hyp P c
  obtain ⟨T, R, hT, hT0, hTe, hR⟩ := tail_split_pt hH (x := -v) (fun k hk => hv k (by omega)) hL hsum hS
  refine ⟨R, ?_, hR, hTe ▸ hT0⟩
  have hu : ∀ n : ℕ, 1 ≤ n → (((-v : ℝ)) : ℂ) ≠ (airyZero n : ℂ) := fun n hn h =>
    hv n hn (Complex.ofReal_injective h)
  unfold Wtip
  rw [airyWindowProd_eq_of_ne 1 (airyZero 1 - d) _ _ hu, hT, ← hTe]
  have ha1 : |airyZero 1| = -airyZero 1 := abs_of_neg (airyZero_neg 1)
  have hne : v + airyZero 1 ≠ 0 := fun h => hv 1 le_rfl (by linarith)
  have e : -airyAiC ((-v : ℝ) : ℂ) ^ 2 * (((-v : ℝ) : ℂ) - ((airyZero 1 - d : ℝ) : ℂ)) /
      (∏ k ∈ Finset.Icc 1 1, (((-v : ℝ) : ℂ) - (airyZero k : ℂ)) ^ 2) * (T : ℂ) =
      ((airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) * T : ℝ) : ℂ) := by
    rw [airyAiC_ofReal]
    simp only [Finset.Icc_self, Finset.prod_singleton]
    rw [ha1, sub_neg_eq_add]
    have hne' : (v : ℂ) + (airyZero 1 : ℂ) ≠ 0 := by exact_mod_cast hne
    have hne3 : -(v : ℂ) - (airyZero 1 : ℂ) ≠ 0 := by
      intro h; apply hne'; linear_combination -h
    push_cast
    field_simp
    ring
  exact e

/-- The cell inequality `Ai(-v)² ≤ K n^{1/3} (v - |a_n|)²` (mean value with `Ai'(-w)² ≤ K √w`, `|a_{n+1}| ≤ 9 n^{2/3}`). -/
lemma airyAi_sq_le_cell : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 2 ≤ n → ∀ v : ℝ, AiryCell n v →
    airyAi (-v) ^ 2 ≤ K * (n : ℝ) ^ (1 / 3 : ℝ) * (v - |airyZero n|) ^ 2 := by
  obtain ⟨K0, hK0, hK⟩ := UpperA4AiryPt.env_bound
  refine ⟨3 * K0, by positivity, fun n hn v hc => ?_⟩
  obtain ⟨hc1, hc2⟩ := hc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have han : airyZero n = -|airyZero n| := by rw [abs_of_neg (airyZero_neg n)]; ring
  have hmono : -airyZero n ≤ -airyZero (n + 1) := by
    have := airyZero_lt_of_lt (by omega : 1 ≤ n) (by omega : n < n + 1)
    linarith
  have hb1 := airyZero_abs_bounds hn
  have hb2 := airyZero_abs_bounds (n := n + 1) (by omega)
  have han' : |airyZero n| = -airyZero n := abs_of_neg (airyZero_neg n)
  have han1 : |airyZero (n + 1)| = -airyZero (n + 1) := abs_of_neg (airyZero_neg (n + 1))
  have hab := abs_nonneg (airyZero (n - 1))
  rw [han'] at hc1 hc2
  rw [han1] at hc2
  have hn2 : (2.5 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) ≤ -airyZero n := hb1.1
  have hpos : (0 : ℝ) < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have hz1 : (1 : ℝ) ≤ -airyZero n := by linarith
  have hv1 : 1 ≤ v := by linarith
  have hv2 : v ≤ -airyZero (n + 1) := by linarith
  -- upper bound on |a_{n+1}|
  have hn1' : ((n + 1 : ℕ) : ℝ) ≤ 2 * n := by push_cast; linarith
  have hup : -airyZero (n + 1) ≤ 9 * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have h1 : ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤ (2 * (n : ℝ)) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hn1' (by norm_num)
    rw [Real.mul_rpow (by norm_num) hn0.le] at h1
    have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := by simp
    have := hb2.2
    nlinarith only [h1, h2, this, hpos]
  have hsq : √(-airyZero (n + 1)) ≤ 3 * (n : ℝ) ^ (1 / 3 : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    have e : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    nlinarith only [hup, e]
  -- mean value
  set C : ℝ := √(3 * K0 * (n : ℝ) ^ (1 / 3 : ℝ)) with hC
  have hn13 : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hn0.le _
  have hbound : ∀ y ∈ Set.uIcc (-v) (airyZero n), ‖airyAi' y‖ ≤ C := by
    intro y hy
    have hy' : min (-v) (airyZero n) ≤ y ∧ y ≤ max (-v) (airyZero n) := hy
    have hmax : max (-v) (airyZero n) ≤ -1 := by
      apply max_le
      · linarith
      · linarith
    have hmin : -(-airyZero (n + 1)) ≤ min (-v) (airyZero n) := by
      apply le_min
      · linarith
      · linarith
    have hw1 : 1 ≤ -y := by linarith [hy'.2]
    have hw2 : -y ≤ -airyZero (n + 1) := by linarith [hy'.1]
    have h1 := hK (-y) hw1
    rw [neg_neg] at h1
    have h2 : √(-y) ≤ 3 * (n : ℝ) ^ (1 / 3 : ℝ) := (Real.sqrt_le_sqrt hw2).trans hsq
    rw [Real.norm_eq_abs]
    apply Real.abs_le_sqrt
    nlinarith only [h1, h2, hK0]
  have hmv : norm (airyAi (-v) - airyAi (airyZero n)) ≤ C * norm (-v - airyZero n) :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hasDerivAt_airyAi y).hasDerivWithinAt) hbound (convex_uIcc _ _)
      Set.right_mem_uIcc Set.left_mem_uIcc
  rw [airyAi_airyZero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have hC2 : C ^ 2 = 3 * K0 * (n : ℝ) ^ (1 / 3 : ℝ) := Real.sq_sqrt (by positivity)
  have hs : |-v - airyZero n| = abs (v - |airyZero n|) := by
    have e : -v - airyZero n = -(v - |airyZero n|) := by rw [han']; ring
    rw [e, abs_neg]
  have hsq2 : airyAi (-v) ^ 2 ≤ (C * |-v - airyZero n|) ^ 2 := by
    rw [← sq_abs (airyAi (-v))]
    exact pow_le_pow_left₀ (abs_nonneg _) hmv 2
  calc airyAi (-v) ^ 2 ≤ (C * |-v - airyZero n|) ^ 2 := hsq2
    _ = 3 * K0 * (n : ℝ) ^ (1 / 3 : ℝ) * (v - |airyZero n|) ^ 2 := by
      rw [mul_pow, hC2, hs, sq_abs]

/-- `v - |a_1| ≥ (9/20) n^{2/3}` in the cell of `a_n`, `n ≥ 2`, and the prefactor bound `0 ≤ pref ≤ 5 n^{-2/3}` (`|d| ≤ 1/100`). -/
lemma pref_le {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hc : AiryCell n v) {d : ℝ} (hd : |d| ≤ 1 / 100) :
    0 ≤ (v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2 ∧
      (v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2 ≤ 5 * (n : ℝ) ^ (-(2 / 3) : ℝ) := by
  obtain ⟨hc1, -⟩ := hc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs := sep_first hn
  have hpos : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have e1 : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ) = 1 := by
    rw [← Real.rpow_add hn0]; norm_num
  have hsep : (9 / 10) * (n : ℝ) ^ (2 / 3 : ℝ) ≤ |airyZero 1 - airyZero n| := by
    have := mul_le_mul_of_nonneg_left hs hpos.le
    nlinarith only [this, e1, abs_nonneg (airyZero 1 - airyZero n)]
  have han : |airyZero n| = -airyZero n := abs_of_neg (airyZero_neg _)
  have han1 : |airyZero (n - 1)| = -airyZero (n - 1) := abs_of_neg (airyZero_neg _)
  have ha1 : |airyZero 1| = -airyZero 1 := abs_of_neg (airyZero_neg _)
  have hz : airyZero n < airyZero 1 := airyZero_lt_of_lt le_rfl (by omega)
  have hz1 : airyZero (n - 1) ≤ airyZero 1 := airyZero_anti le_rfl (by omega)
  rw [abs_of_pos (by linarith : 0 < airyZero 1 - airyZero n)] at hsep
  have hq : (9 / 20) * (n : ℝ) ^ (2 / 3 : ℝ) ≤ v - |airyZero 1| := by
    rw [han1, han] at hc1; rw [ha1]; linarith
  have hn23 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith) (by norm_num)
  set q : ℝ := v - |airyZero 1| with hqd
  have hd' := abs_le.1 hd
  refine ⟨div_nonneg (by linarith) (sq_nonneg _), ?_⟩
  have hnn : (n : ℝ) ^ (-(2 / 3) : ℝ) = ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹ := Real.rpow_neg hn0.le _
  rw [hnn, div_le_iff₀ (by nlinarith only [hq, hn23])]
  have hqp : 0 < q := by nlinarith only [hq, hn23]
  have hinv : 5 * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹ * q ^ 2 ≥ 5 * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹ * (9 / 20 * (n : ℝ) ^ (2 / 3 : ℝ)) * q := by
    have : 0 ≤ ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹ := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 5 * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹ * q), this]
  have e : 5 * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹ * (9 / 20 * (n : ℝ) ^ (2 / 3 : ℝ)) = 9 / 4 := by
    field_simp; ring
  rw [e] at hinv
  linarith only [hinv, hq, hn23, hd'.1]

/-- The comb off the cell centre: `∏_{k ≠ n} (1 + ε_k²/(-v - a_k)²) ≤ e^{4B}` when `∑_{k ≠ n} ε_k²/(a_n - a_k)² ≤ B`. -/
lemma comb_erase_le {n L : ℕ} (hn : 2 ≤ n) {v : ℝ} (hc : AiryCell n v) (e : ℕ → ℝ) {B : ℝ}
    (hB : ∑ k ∈ (Finset.Icc 2 L).erase n, e k ^ 2 / (airyZero n - airyZero k) ^ 2 ≤ B) :
    ∏ k ∈ (Finset.Icc 2 L).erase n, (1 + e k ^ 2 / (-v - airyZero k) ^ 2) ≤ Real.exp (4 * B) := by
  have hk : ∀ k ∈ (Finset.Icc 2 L).erase n, 1 + e k ^ 2 / (-v - airyZero k) ^ 2 ≤
      Real.exp (4 * (e k ^ 2 / (airyZero n - airyZero k) ^ 2)) := by
    intro k hkm
    obtain ⟨hkn, hk2⟩ := Finset.mem_erase.1 hkm
    have hk2' := (Finset.mem_Icc.1 hk2).1
    have hh := cell_half hn hc (by omega) hkn
    have hne : airyZero n - airyZero k ≠ 0 :=
      sub_ne_zero.2 (airyZero_ne_of_ne (by omega) (by omega) (Ne.symm hkn))
    have hY : 0 < (airyZero n - airyZero k) ^ 2 := by positivity
    have hsq : (airyZero n - airyZero k) ^ 2 ≤ 4 * (-v - airyZero k) ^ 2 := by
      have := sq_le_sq' (by linarith [abs_nonneg (-v - airyZero k), neg_abs_le (airyZero n - airyZero k)] :
        -(2 * |-v - airyZero k|) ≤ airyZero n - airyZero k) (by linarith [le_abs_self (airyZero n - airyZero k)] :
        airyZero n - airyZero k ≤ 2 * |-v - airyZero k|)
      rw [mul_pow, sq_abs] at this
      linarith
    have hX : 0 < (-v - airyZero k) ^ 2 := by linarith
    have h1 : e k ^ 2 / (-v - airyZero k) ^ 2 ≤ 4 * (e k ^ 2 / (airyZero n - airyZero k) ^ 2) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hX hY]
      nlinarith only [hsq, sq_nonneg (e k)]
    calc 1 + e k ^ 2 / (-v - airyZero k) ^ 2 ≤ 1 + 4 * (e k ^ 2 / (airyZero n - airyZero k) ^ 2) := by linarith
      _ ≤ _ := by linarith [Real.add_one_le_exp (4 * (e k ^ 2 / (airyZero n - airyZero k) ^ 2))]
  calc ∏ k ∈ (Finset.Icc 2 L).erase n, (1 + e k ^ 2 / (-v - airyZero k) ^ 2)
      ≤ ∏ k ∈ (Finset.Icc 2 L).erase n, Real.exp (4 * (e k ^ 2 / (airyZero n - airyZero k) ^ 2)) :=
        Finset.prod_le_prod₀ (fun k _ => add_nonneg zero_le_one (by positivity)) (fun k hkm => hk k hkm)
    _ = Real.exp (∑ k ∈ (Finset.Icc 2 L).erase n, 4 * (e k ^ 2 / (airyZero n - airyZero k) ^ 2)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (4 * B) := by
        apply Real.exp_le_exp.2
        rw [← Finset.mul_sum]; linarith

/-- **`wtip_near_site`: the near-site upper bound.**  For `n ≥ 2`, `|d| ≤ 1/100`, `v` in the Airy cell of `a_n` with `-v` off the
zeros, `S` bounding the point displacement sum and `B` bounding `∑_{k ≠ n} ε_k²/(a_n - a_k)²` (`k ∈ [2, L]`, `n ≤ L`):
`‖W_D^tip(-v; d)‖ ≤ 5 K e^{4B + S} n^{-1/3} ((v - |a_n|)² + ε_n²)` with `K` absolute. -/
theorem wtip_near_site : ∃ K : ℝ, 0 ≤ K ∧ ∀ (P : UpperParams) (c d : ℝ), |d| ≤ 1 / 100 → ∀ {n L : ℕ}, 2 ≤ n → n ≤ L →
    (∀ k : ℕ, L < k → epsU P c k = 0) → ∀ {v : ℝ}, AiryCell n v → (∀ k : ℕ, 1 ≤ k → -v ≠ airyZero k) →
    ∀ {S B : ℝ}, Summable (defectPt (uSite P.toCutoffParams c) (-v)) →
      ∑' k, defectPt (uSite P.toCutoffParams c) (-v) k ≤ S →
      ∑ k ∈ (Finset.Icc 2 L).erase n, epsU P c k ^ 2 / (airyZero n - airyZero k) ^ 2 ≤ B →
      ‖Wtip P c d ((-v : ℝ) : ℂ)‖ ≤
        K * Real.exp (4 * B + S) * (n : ℝ) ^ (-(1 / 3) : ℝ) * ((v - |airyZero n|) ^ 2 + epsU P c n ^ 2) := by
  obtain ⟨K, hK0, hK⟩ := airyAi_sq_le_cell
  refine ⟨5 * K, by positivity, fun P c d hd n L hn hnL hL v hc hv S B hsum hS hB => ?_⟩
  obtain ⟨R, hW, hR, hT0⟩ := wtip_pt_real P c d hv hL hsum hS
  have hn2 : 2 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hp0, hp⟩ := pref_le hn hc hd
  have hAi := hK n hn2 v hc
  have han : |airyZero n| = -airyZero n := abs_of_neg (airyZero_neg n)
  have hs2 : (-v - airyZero n) ^ 2 = (v - |airyZero n|) ^ 2 := by rw [han]; ring
  have hs0 : v - |airyZero n| ≠ 0 := fun h => hv n (by omega) (by rw [han] at h; linarith)
  have hs2pos : 0 < (v - |airyZero n|) ^ 2 := by positivity
  have hnI : n ∈ Finset.Icc 2 L := Finset.mem_Icc.2 ⟨hn2, hnL⟩
  have hprod := Finset.mul_prod_erase (Finset.Icc 2 L) (fun k => 1 + epsU P c k ^ 2 / (-v - airyZero k) ^ 2) hnI
  rw [hs2] at hprod
  have hQ := comb_erase_le (L := L) hn2 hc (epsU P c) hB
  have hQ0 : 0 ≤ ∏ k ∈ (Finset.Icc 2 L).erase n, (1 + epsU P c k ^ 2 / (-v - airyZero k) ^ 2) :=
    Finset.prod_nonneg fun k _ => add_nonneg zero_le_one (by positivity)
  set Q := ∏ k ∈ (Finset.Icc 2 L).erase n, (1 + epsU P c k ^ 2 / (-v - airyZero k) ^ 2) with hQdef
  set s := v - |airyZero n| with hsdef
  set ε := epsU P c n with hε
  have hR1 : 1 + R ≤ Real.exp S := by linarith [(abs_le.1 hR).2]
  have hA0 : 0 ≤ airyAi (-v) ^ 2 := sq_nonneg _
  rw [hW, Complex.norm_real, Real.norm_eq_abs]
  set pr := (v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2 with hpr
  rw [← hprod]
  rw [abs_of_nonneg (by rw [hprod]; exact mul_nonneg (mul_nonneg hA0 hp0) hT0)] 
  set m : ℝ := (n : ℝ) ^ (1 / 3 : ℝ) with hm
  have hm0 : 0 < m := Real.rpow_pos_of_pos hn0 _
  have hmm : m * (n : ℝ) ^ (-(2 / 3) : ℝ) = (n : ℝ) ^ (-(1 / 3) : ℝ) := by
    rw [hm, ← Real.rpow_add hn0]; norm_num
  have hE : (1 + ε ^ 2 / s ^ 2) * Q * (1 + R) ≤ (1 + ε ^ 2 / s ^ 2) * Real.exp (4 * B + S) := by
    have h1 : Q * (1 + R) ≤ Real.exp (4 * B + S) := by
      rw [Real.exp_add]
      calc Q * (1 + R) ≤ Q * Real.exp S := mul_le_mul_of_nonneg_left hR1 hQ0
        _ ≤ Real.exp (4 * B) * Real.exp S := mul_le_mul_of_nonneg_right hQ (Real.exp_pos _).le
    have h2 : 0 ≤ 1 + ε ^ 2 / s ^ 2 := by positivity
    calc (1 + ε ^ 2 / s ^ 2) * Q * (1 + R) = (1 + ε ^ 2 / s ^ 2) * (Q * (1 + R)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 h2
  have hAe : airyAi (-v) ^ 2 * (1 + ε ^ 2 / s ^ 2) ≤ K * m * (s ^ 2 + ε ^ 2) := by
    have h2 : 0 ≤ 1 + ε ^ 2 / s ^ 2 := by positivity
    calc airyAi (-v) ^ 2 * (1 + ε ^ 2 / s ^ 2) ≤ K * m * s ^ 2 * (1 + ε ^ 2 / s ^ 2) :=
          mul_le_mul_of_nonneg_right hAi h2
      _ = K * m * (s ^ 2 + ε ^ 2) := by field_simp
  have hE0 : 0 ≤ Real.exp (4 * B + S) := (Real.exp_pos _).le
  have hp0' : 0 ≤ (n : ℝ) ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hn0.le _
  calc airyAi (-v) ^ 2 * pr * ((1 + ε ^ 2 / s ^ 2) * Q * (1 + R))
      ≤ airyAi (-v) ^ 2 * pr * ((1 + ε ^ 2 / s ^ 2) * Real.exp (4 * B + S)) :=
        mul_le_mul_of_nonneg_left hE (mul_nonneg hA0 hp0)
    _ = (airyAi (-v) ^ 2 * (1 + ε ^ 2 / s ^ 2)) * pr * Real.exp (4 * B + S) := by ring
    _ ≤ (K * m * (s ^ 2 + ε ^ 2)) * (5 * (n : ℝ) ^ (-(2 / 3) : ℝ)) * Real.exp (4 * B + S) := by
        gcongr
    _ = 5 * K * Real.exp (4 * B + S) * (n : ℝ) ^ (-(1 / 3) : ℝ) * (s ^ 2 + ε ^ 2) := by
        rw [← hmm]; ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.wtip_near_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wtip_near_site

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- `W_D^tip` is real at a real point off the Airy zeros: the complex form of `wtip_pt_factor`. -/
theorem wtip_pt_realOf (D : UpperDatum) (P : UpperParams) (c d : ℝ) {v : ℝ} (hv : ∀ k : ℕ, 1 ≤ k → -v ≠ airyZero k) {L : ℕ}
    (hL : ∀ k : ℕ, L < k → UpperE8.epsUOf D P c k = 0) {S : ℝ}
    (hsum : Summable (defectPt (UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c) (-v)))
    (hS : ∑' k, defectPt (UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c) (-v) k ≤ S) :
    ∃ R : ℝ, WtipOf D P c d ((-v : ℝ) : ℂ) =
        ((airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) *
          ((∏ k ∈ Finset.Icc 2 L, (1 + UpperE8.epsUOf D P c k ^ 2 / (-v - airyZero k) ^ 2)) * (1 + R)) : ℝ) : ℂ) ∧
      |R| ≤ Real.exp S - 1 ∧ 0 ≤ (∏ k ∈ Finset.Icc 2 L, (1 + UpperE8.epsUOf D P c k ^ 2 / (-v - airyZero k) ^ 2)) * (1 + R) := by
  have hH := wtip_tail_hypOf D P c
  obtain ⟨T, R, hT, hT0, hTe, hR⟩ := tail_split_pt hH (x := -v) (fun k hk => hv k (by omega)) hL hsum hS
  refine ⟨R, ?_, hR, hTe ▸ hT0⟩
  have hu : ∀ n : ℕ, 1 ≤ n → (((-v : ℝ)) : ℂ) ≠ (airyZero n : ℂ) := fun n hn h =>
    hv n hn (Complex.ofReal_injective h)
  unfold WtipOf
  rw [airyWindowProd_eq_of_ne 1 (airyZero 1 - d) _ _ hu, hT, ← hTe]
  have ha1 : |airyZero 1| = -airyZero 1 := abs_of_neg (airyZero_neg 1)
  have hne : v + airyZero 1 ≠ 0 := fun h => hv 1 le_rfl (by linarith)
  have e : -airyAiC ((-v : ℝ) : ℂ) ^ 2 * (((-v : ℝ) : ℂ) - ((airyZero 1 - d : ℝ) : ℂ)) /
      (∏ k ∈ Finset.Icc 1 1, (((-v : ℝ) : ℂ) - (airyZero k : ℂ)) ^ 2) * (T : ℂ) =
      ((airyAi (-v) ^ 2 * ((v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2) * T : ℝ) : ℂ) := by
    rw [airyAiC_ofReal]
    simp only [Finset.Icc_self, Finset.prod_singleton]
    rw [ha1, sub_neg_eq_add]
    have hne' : (v : ℂ) + (airyZero 1 : ℂ) ≠ 0 := by exact_mod_cast hne
    have hne3 : -(v : ℂ) - (airyZero 1 : ℂ) ≠ 0 := by
      intro h; apply hne'; linear_combination -h
    push_cast
    field_simp
    ring
  exact e


/-- **`wtip_near_site`: the near-site upper bound.**  For `n ≥ 2`, `|d| ≤ 1/100`, `v` in the Airy cell of `a_n` with `-v` off the
zeros, `S` bounding the point displacement sum and `B` bounding `∑_{k ≠ n} ε_k²/(a_n - a_k)²` (`k ∈ [2, L]`, `n ≤ L`):
`‖W_D^tip(-v; d)‖ ≤ 5 K e^{4B + S} n^{-1/3} ((v - |a_n|)² + ε_n²)` with `K` absolute. -/
theorem wtip_near_siteOf (D : UpperDatum) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (P : UpperParams) (c d : ℝ), |d| ≤ 1 / 100 → ∀ {n L : ℕ}, 2 ≤ n → n ≤ L →
    (∀ k : ℕ, L < k → UpperE8.epsUOf D P c k = 0) → ∀ {v : ℝ}, AiryCell n v → (∀ k : ℕ, 1 ≤ k → -v ≠ airyZero k) →
    ∀ {S B : ℝ}, Summable (defectPt (UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c) (-v)) →
      ∑' k, defectPt (UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c) (-v) k ≤ S →
      ∑ k ∈ (Finset.Icc 2 L).erase n, UpperE8.epsUOf D P c k ^ 2 / (airyZero n - airyZero k) ^ 2 ≤ B →
      ‖WtipOf D P c d ((-v : ℝ) : ℂ)‖ ≤
        K * Real.exp (4 * B + S) * (n : ℝ) ^ (-(1 / 3) : ℝ) * ((v - |airyZero n|) ^ 2 + UpperE8.epsUOf D P c n ^ 2) := by
  obtain ⟨K, hK0, hK⟩ := airyAi_sq_le_cell
  refine ⟨5 * K, by positivity, fun P c d hd n L hn hnL hL v hc hv S B hsum hS hB => ?_⟩
  obtain ⟨R, hW, hR, hT0⟩ := wtip_pt_realOf D P c d hv hL hsum hS
  have hn2 : 2 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hp0, hp⟩ := pref_le hn hc hd
  have hAi := hK n hn2 v hc
  have han : |airyZero n| = -airyZero n := abs_of_neg (airyZero_neg n)
  have hs2 : (-v - airyZero n) ^ 2 = (v - |airyZero n|) ^ 2 := by rw [han]; ring
  have hs0 : v - |airyZero n| ≠ 0 := fun h => hv n (by omega) (by rw [han] at h; linarith)
  have hs2pos : 0 < (v - |airyZero n|) ^ 2 := by positivity
  have hnI : n ∈ Finset.Icc 2 L := Finset.mem_Icc.2 ⟨hn2, hnL⟩
  have hprod := Finset.mul_prod_erase (Finset.Icc 2 L) (fun k => 1 + UpperE8.epsUOf D P c k ^ 2 / (-v - airyZero k) ^ 2) hnI
  rw [hs2] at hprod
  have hQ := comb_erase_le (L := L) hn2 hc (UpperE8.epsUOf D P c) hB
  have hQ0 : 0 ≤ ∏ k ∈ (Finset.Icc 2 L).erase n, (1 + UpperE8.epsUOf D P c k ^ 2 / (-v - airyZero k) ^ 2) :=
    Finset.prod_nonneg fun k _ => add_nonneg zero_le_one (by positivity)
  set Q := ∏ k ∈ (Finset.Icc 2 L).erase n, (1 + UpperE8.epsUOf D P c k ^ 2 / (-v - airyZero k) ^ 2) with hQdef
  set s := v - |airyZero n| with hsdef
  set ε := UpperE8.epsUOf D P c n with hε
  have hR1 : 1 + R ≤ Real.exp S := by linarith [(abs_le.1 hR).2]
  have hA0 : 0 ≤ airyAi (-v) ^ 2 := sq_nonneg _
  rw [hW, Complex.norm_real, Real.norm_eq_abs]
  set pr := (v - |airyZero 1| - d) / (v - |airyZero 1|) ^ 2 with hpr
  rw [← hprod]
  rw [abs_of_nonneg (by rw [hprod]; exact mul_nonneg (mul_nonneg hA0 hp0) hT0)] 
  set m : ℝ := (n : ℝ) ^ (1 / 3 : ℝ) with hm
  have hm0 : 0 < m := Real.rpow_pos_of_pos hn0 _
  have hmm : m * (n : ℝ) ^ (-(2 / 3) : ℝ) = (n : ℝ) ^ (-(1 / 3) : ℝ) := by
    rw [hm, ← Real.rpow_add hn0]; norm_num
  have hE : (1 + ε ^ 2 / s ^ 2) * Q * (1 + R) ≤ (1 + ε ^ 2 / s ^ 2) * Real.exp (4 * B + S) := by
    have h1 : Q * (1 + R) ≤ Real.exp (4 * B + S) := by
      rw [Real.exp_add]
      calc Q * (1 + R) ≤ Q * Real.exp S := mul_le_mul_of_nonneg_left hR1 hQ0
        _ ≤ Real.exp (4 * B) * Real.exp S := mul_le_mul_of_nonneg_right hQ (Real.exp_pos _).le
    have h2 : 0 ≤ 1 + ε ^ 2 / s ^ 2 := by positivity
    calc (1 + ε ^ 2 / s ^ 2) * Q * (1 + R) = (1 + ε ^ 2 / s ^ 2) * (Q * (1 + R)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 h2
  have hAe : airyAi (-v) ^ 2 * (1 + ε ^ 2 / s ^ 2) ≤ K * m * (s ^ 2 + ε ^ 2) := by
    have h2 : 0 ≤ 1 + ε ^ 2 / s ^ 2 := by positivity
    calc airyAi (-v) ^ 2 * (1 + ε ^ 2 / s ^ 2) ≤ K * m * s ^ 2 * (1 + ε ^ 2 / s ^ 2) :=
          mul_le_mul_of_nonneg_right hAi h2
      _ = K * m * (s ^ 2 + ε ^ 2) := by field_simp
  have hE0 : 0 ≤ Real.exp (4 * B + S) := (Real.exp_pos _).le
  have hp0' : 0 ≤ (n : ℝ) ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hn0.le _
  calc airyAi (-v) ^ 2 * pr * ((1 + ε ^ 2 / s ^ 2) * Q * (1 + R))
      ≤ airyAi (-v) ^ 2 * pr * ((1 + ε ^ 2 / s ^ 2) * Real.exp (4 * B + S)) :=
        mul_le_mul_of_nonneg_left hE (mul_nonneg hA0 hp0)
    _ = (airyAi (-v) ^ 2 * (1 + ε ^ 2 / s ^ 2)) * pr * Real.exp (4 * B + S) := by ring
    _ ≤ (K * m * (s ^ 2 + ε ^ 2)) * (5 * (n : ℝ) ^ (-(2 / 3) : ℝ)) * Real.exp (4 * B + S) := by
        gcongr
    _ = 5 * K * Real.exp (4 * B + S) * (n : ℝ) ^ (-(1 / 3) : ℝ) * (s ^ 2 + ε ^ 2) := by
        rw [← hmm]; ring


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.wtip_pt_realOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wtip_pt_realOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.wtip_near_siteOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wtip_near_siteOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
