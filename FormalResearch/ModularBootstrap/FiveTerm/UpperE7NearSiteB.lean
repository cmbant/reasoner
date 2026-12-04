module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7CellTotal
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Eps
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Quantile
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1XSize
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Tilde
public import FormalResearch.Special.AiryZeroSpacing

/-!
# FIVE-U package E7, part 47: the comb constant `B` of the near-site bound (E7.9b)

`nearSite_B_bound` bounds the comb constant of `wtip_near_site` uniformly in `n` and `L`:
`∑_{k ∈ [2,L] ∖ {n}} ε_{k,u}²/(a_n - a_k)² ≤ B0` for `c ≥ c1`, with `B0`, `c1` depending only on `P` and `Ce`
(`HeightHyps P Ce c` supplies the E1 height clauses).  Route:
* `ε_{k,u}² ≤ K λ` for `k ≥ 2` (`eps_sq_bound`, fed with `tilde_derivs`, `chiSh_sizes`, `quantile_clauses`);
* the pair separation `(a_n - a_k)² ≥ 3.24 (n-k)² / q²`, `q = max(n,k)^{1/3}` (`airyZero_abs_sub_ge`);
* for `n ≤ 4 N_split`: `λ q² ≤ 1` (cube of `λ³ = 1/(k_tip c)²`), so the sum is `≤ (K/3.24) ∑_{j ∈ ℤ} 1/j²`;
* for `n > 4 N_split`: only the `≤ 2 N_split` sites contribute, each `≤ 4K/(3.24 n)`, and `N_split/n ≤ 1/4`.
Class: proved.
-/

@[expose] public section

open Filter Topology Set Finset
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Window
  FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.FiveTerm.UpperE8

lemma nearB_rpow_cube (M : ℝ) (hM : 0 ≤ M) : (M ^ (1 / 3 : ℝ)) ^ 3 = M := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hM]
  norm_num

lemma nearB_cube_le {l q M : ℝ} (hl : 0 ≤ l) (hq3 : q ^ 3 = M) (hlM : l ^ 3 * M ^ 2 ≤ 1) :
    l * q ^ 2 ≤ 1 := by
  have h : (l * q ^ 2) ^ 3 ≤ 1 := by
    have e : (l * q ^ 2) ^ 3 = l ^ 3 * M ^ 2 := by
      rw [← hq3]
      ring
    linarith
  exact (pow_le_one_iff_of_nonneg (mul_nonneg hl (sq_nonneg _)) (by norm_num)).1 h

/-- Pair separation: for `0 ≤ f ≤ A`, `f/(a_n - a_k)² ≤ A q²/(3.24 (n-k)²)` with `q = max(n,k)^{1/3}`. -/
lemma nearB_pair_term {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hne : k ≠ n) {f A : ℝ}
    (hf0 : 0 ≤ f) (hfA : f ≤ A) :
    f / (airyZero n - airyZero k) ^ 2 ≤
      A * (((max n k : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ^ 2 / (3.24 * ((n : ℝ) - k) ^ 2) := by
  have hsep := airyZero_abs_sub_ge (k := k) (n := n) hk hn hne
  have hM1 : (1 : ℝ) ≤ ((max n k : ℕ) : ℝ) := by exact_mod_cast le_max_of_le_left hn
  have hq1 : (1 : ℝ) ≤ ((max n k : ℕ) : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
  rw [Real.rpow_neg (Nat.cast_nonneg _)] at hsep
  generalize ((max n k : ℕ) : ℝ) ^ (1 / 3 : ℝ) = q at hsep hq1 ⊢
  have hx : (n : ℝ) - k ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (Ne.symm hne))
  have hq0 : 0 < q := by linarith
  have h0 : 0 ≤ 1.8 * |(n : ℝ) - k| * q⁻¹ := by positivity
  have hsq := pow_le_pow_left₀ h0 hsep 2
  rw [sq_abs] at hsq
  have hx2 : (1.8 * |(n : ℝ) - k| * q⁻¹) ^ 2 = 3.24 * ((n : ℝ) - k) ^ 2 / q ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs, inv_pow]
    norm_num
    field_simp
  have hpos : 0 < (1.8 * |(n : ℝ) - k| * q⁻¹) ^ 2 := by
    rw [hx2]
    exact div_pos (mul_pos (by norm_num) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hx))))
      (pow_pos hq0 2)
  have hA0 : 0 ≤ A := hf0.trans hfA
  calc f / (airyZero n - airyZero k) ^ 2 ≤ A / (airyZero n - airyZero k) ^ 2 :=
        div_le_div_of_nonneg_right hfA (sq_nonneg _)
    _ ≤ A / (1.8 * |(n : ℝ) - k| * q⁻¹) ^ 2 := div_le_div_of_nonneg_left hA0 hpos hsq
    _ = A * q ^ 2 / (3.24 * ((n : ℝ) - k) ^ 2) := by rw [hx2, div_div_eq_mul_div]

/-- The comb sum of the reciprocal squares: `∑_{k ∈ S} 1/(n-k)² ≤ ∑_{j ∈ ℤ} 1/j²`. -/
lemma nearB_sum_inv_sq (n : ℕ) (S : Finset ℕ) :
    ∑ k ∈ S, 1 / ((n : ℝ) - k) ^ 2 ≤ ∑' j : ℤ, 1 / (j : ℝ) ^ 2 := by
  have hsum : Summable (fun j : ℤ => 1 / (j : ℝ) ^ 2) := Real.summable_one_div_int_pow.2 (by norm_num)
  have hinj : Set.InjOn (fun k : ℕ => (n : ℤ) - k) S := by
    intro a _ b _ h
    simp only at h
    omega
  calc ∑ k ∈ S, 1 / ((n : ℝ) - k) ^ 2
      = ∑ k ∈ S, (fun j : ℤ => 1 / (j : ℝ) ^ 2) ((n : ℤ) - k) := by
        apply Finset.sum_congr rfl
        intro k _
        simp
    _ = ∑ j ∈ S.image (fun k : ℕ => (n : ℤ) - k), 1 / (j : ℝ) ^ 2 :=
        (Finset.sum_image (f := fun j : ℤ => 1 / (j : ℝ) ^ 2) hinj).symm
    _ ≤ ∑' j : ℤ, 1 / (j : ℝ) ^ 2 := hsum.sum_le_tsum _ (fun j _ => by positivity)

/-- **`nearSite_B_bound`: the comb constant of the near-site bound is uniformly bounded.**
For `P` with `ν_0 ≤ k_tip/10` and any `Ce`, there are `B0 ≥ 0` and `c1` such that for `c ≥ c1` with the E1 height
clauses `HeightHyps P Ce c`, and all `1 ≤ n ≤ L`, `∑_{k ∈ [2,L] ∖ {n}} ε_{k,u}²/(a_n - a_k)² ≤ B0`. -/
theorem nearSite_B_bound (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) (Ce : ℝ) :
    ∃ B0 c1 : ℝ, 0 ≤ B0 ∧ ∀ c : ℝ, c1 ≤ c → HeightHyps P Ce c →
      ∀ n L : ℕ, 1 ≤ n → n ≤ L →
        ∑ k ∈ (Finset.Icc 2 L).erase n, epsU P c k ^ 2 / (airyZero n - airyZero k) ^ 2 ≤ B0 := by
  obtain ⟨B, Kw, hB, hKw, c1t, hc1t, htd⟩ := tilde_derivs P.toCutoffParams hν
  obtain ⟨Ks, hKs, c1s, hc1s, hsz⟩ := chiSh_sizes P.toCutoffParams
  obtain ⟨c1q, hc1q, hq⟩ := quantile_clauses P.toCutoffParams
  have hkt := kTip_pos
  have hν0 := P.ν0_pos
  have hCe1 : (0 : ℝ) ≤ max Ce 1 := le_trans zero_le_one (le_max_right _ _)
  obtain ⟨K1, hK1def⟩ : ∃ K1 : ℝ, K1 = kappaComb ^ 2 * B ^ 2 * 16 ^ 2 * (25 / 4) * max Ce 1 := ⟨_, rfl⟩
  have hK1 : 0 ≤ K1 := by
    rw [hK1def]
    exact mul_nonneg (by positivity) hCe1
  have hZ : 0 ≤ ∑' j : ℤ, 1 / (j : ℝ) ^ 2 := tsum_nonneg fun j => by positivity
  refine ⟨K1 / 3.24 * (∑' j : ℤ, 1 / (j : ℝ) ^ 2) + 2 * K1 / 3.24,
    max (max (max c1t c1s) c1q) (max 1 (1 / kTip)), ?_, ?_⟩
  · have h1 := mul_nonneg (div_nonneg hK1 (by norm_num : (0 : ℝ) ≤ 3.24)) hZ
    have h2 : 0 ≤ 2 * K1 / 3.24 := div_nonneg (mul_nonneg (by norm_num) hK1) (by norm_num)
    linarith
  intro c hc hH n L hn hnL
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcT, hcS⟩, hcQ⟩, hc1, hcinv⟩ := hc
  have hc0 : 0 < c := by linarith
  have hkc : 1 ≤ kTip * c := by
    have h := (div_le_iff₀ hkt).1 hcinv
    rw [mul_comm]
    exact h
  obtain ⟨hH1, hH2, hH3⟩ := hH
  have hNle : ((Nsplit P.toCutoffParams c : ℕ) : ℝ) ≤ P.ν0 * c :=
    Nat.floor_le (mul_nonneg hν0.le hc0.le)
  have hN2c : ((Nsplit P.toCutoffParams c : ℕ) : ℝ) ≤ kTip / 10 * c := by
    have := mul_le_mul_of_nonneg_right hν hc0.le
    linarith
  have hkc0 : 0 ≤ kTip * c := (mul_pos hkt hc0).le
  have hkN : ∀ j : ℕ, j ≤ 2 * Nsplit P.toCutoffParams c → (j : ℝ) ≤ kTip / 4 * c := by
    intro j hj
    have : (j : ℝ) ≤ 2 * ((Nsplit P.toCutoffParams c : ℕ) : ℝ) := by exact_mod_cast hj
    nlinarith
  have hlam0 : 0 < lam c := lam_pos' hc0
  have hlam3 : lam c ^ 3 = 1 / (kTip * c) ^ 2 := lambdaComb_cube hc0
  have hlam1 : lam c ≤ 1 := by
    have h3 : lam c ^ 3 ≤ 1 := by
      rw [hlam3, div_le_one (pow_pos (mul_pos hkt hc0) 2)]
      nlinarith
    exact (pow_le_one_iff_of_nonneg hlam0.le (by norm_num)).1 h3
  obtain ⟨t1, t2, t3, hch, hwin, hat⟩ := htd c hcT
  have hzero : ∀ k : ℕ, 2 * Nsplit P.toCutoffParams c < k → epsU P c k = 0 := by
    intro k hk
    unfold epsU
    split_ifs with h
    · exfalso
      have := h.2
      omega
    · rfl
  have hN2 : ∀ j : ℕ, j ≤ 2 * Nsplit P.toCutoffParams c →
      (j : ℝ) ≤ 2 * ((Nsplit P.toCutoffParams c : ℕ) : ℝ) := fun j hj => by exact_mod_cast hj
  have hderiv : ∀ j : ℕ, 2 ≤ j → j ≤ 2 * Nsplit P.toCutoffParams c →
      |deriv (sigmaHat P.toCutoffParams c) (chiTilde P.toCutoffParams c (j : ℝ))| ≤ B / lam c := by
    intro j hj hj2
    have hx := hat (j : ℝ) (by exact_mod_cast (by omega : 1 ≤ j)) (hN2 j hj2)
    have hxi : xiStar < chiTilde P.toCutoffParams c (j : ℝ) := by
      have : 0 < Kw / c := div_pos (by linarith) hc0
      linarith [hx.1]
    have hd : HasDerivAt (sigmaHat P.toCutoffParams c)
        (t1 (chiTilde P.toCutoffParams c (j : ℝ)) / lam c) (chiTilde P.toCutoffParams c (j : ℝ)) :=
      (hch _ hxi).1.div_const (lam c)
    rw [hd.deriv, abs_div, abs_of_pos hlam0]
    exact div_le_div_of_nonneg_right (hwin _ hx.1 hx.2.1).2.1 hlam0.le
  have hr : ∀ j : ℕ, 2 ≤ j → j ≤ 2 * Nsplit P.toCutoffParams c →
      xiStar < chiSh P.toCutoffParams c (j : ℝ) ∧
        chiSh P.toCutoffParams c (j : ℝ) - xiStar ≤ 5 / 2 * epsA c (j : ℝ) := by
    intro j hj hj2
    have h := hsz c hcS (j : ℝ) (by exact_mod_cast (by omega : 1 ≤ j)) (hkN j hj2)
    exact ⟨h.1, h.2.2.1⟩
  have hM : ∀ j : ℕ, 1 ≤ j → 1 / (deriv (Mc P.toCutoffParams c) (chiSh P.toCutoffParams c (j : ℝ)) *
      (chiSh P.toCutoffParams c (j : ℝ) - xiStar)) ≤ 16 / (j : ℝ) := fun j hj =>
    (hq c hcQ (j : ℝ) (by exact_mod_cast hj)).2.2.2.2.1
  have heps : ∀ j : ℕ, 2 ≤ j → 0 ≤ epsPrime P c j := fun j hj => (hH1 j hj).2.2.1
  have heta : ∀ j : ℕ, 2 ≤ j → j ≤ 2 * Nsplit P.toCutoffParams c →
      eta P c j ^ 2 ≤ max Ce 1 * lam c * (j : ℝ) ^ (2 / 3 : ℝ) := by
    intro j hj hj2
    have hr1 : (1 : ℝ) ≤ max Ce 1 := le_max_right _ _
    have hp1 : (1 : ℝ) ≤ (j : ℝ) ^ (2 / 3 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ j)) (by norm_num)
    have hp0 : (0 : ℝ) ≤ (j : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    by_cases hn0 : P.n0 < j
    · have h1 := hH2 j hn0 hj2
      have h2 : Ce * lam c * (j : ℝ) ^ (2 / 3 : ℝ) ≤ max Ce 1 * lam c * (j : ℝ) ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hlam0.le) hp0
      linarith
    · have h1 := hH3 j hj (not_lt.1 hn0)
      have h3 : 1 ≤ max Ce 1 * (j : ℝ) ^ (2 / 3 : ℝ) := by nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 hlam0.le
      nlinarith
  have hsite : ∀ k : ℕ, 2 ≤ k → epsU P c k ^ 2 ≤ K1 * lam c := fun k hk => by
    rw [hK1def]
    exact eps_sq_bound P hc0 (B := B) (C5 := 16) (Ce := max Ce 1) hCe1 hderiv hr hM heps heta k hk
  by_cases hcase : n ≤ 4 * Nsplit P.toCutoffParams c
  · -- Case A: `n ≤ 4 N_split`, so `λ q² ≤ 1` on every site
    have hper : ∀ k ∈ (Finset.Icc 2 L).erase n,
        epsU P c k ^ 2 / (airyZero n - airyZero k) ^ 2 ≤ K1 / 3.24 * (1 / ((n : ℝ) - k) ^ 2) := by
      intro k hkS
      obtain ⟨hkn, hk2⟩ := Finset.mem_erase.1 hkS
      have hk2' : 2 ≤ k := (Finset.mem_Icc.1 hk2).1
      by_cases hkN2 : k ≤ 2 * Nsplit P.toCutoffParams c
      · have hpt := nearB_pair_term (by omega : 1 ≤ n) (by omega : 1 ≤ k) hkn (sq_nonneg (epsU P c k))
          (hsite k hk2')
        have hMle : ((max n k : ℕ) : ℝ) ≤ kTip * c := by
          have h1 : max n k ≤ 4 * Nsplit P.toCutoffParams c := by omega
          have h2 : ((max n k : ℕ) : ℝ) ≤ 4 * ((Nsplit P.toCutoffParams c : ℕ) : ℝ) := by
            exact_mod_cast h1
          nlinarith
        have hyq := nearB_cube_le (l := lam c) (q := ((max n k : ℕ) : ℝ) ^ (1 / 3 : ℝ))
          (M := ((max n k : ℕ) : ℝ)) hlam0.le
          (nearB_rpow_cube _ (Nat.cast_nonneg _)) (by
            rw [hlam3, div_mul_eq_mul_div, div_le_one (pow_pos (mul_pos hkt hc0) 2), one_mul]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) hMle 2)
        have h5 : K1 * lam c * (((max n k : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ^ 2 ≤ K1 := by
          calc K1 * lam c * (((max n k : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ^ 2
              = K1 * (lam c * (((max n k : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ^ 2) := by ring
            _ ≤ K1 * 1 := mul_le_mul_of_nonneg_left hyq hK1
            _ = K1 := mul_one K1
        calc epsU P c k ^ 2 / (airyZero n - airyZero k) ^ 2
            ≤ K1 * lam c * (((max n k : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ^ 2 / (3.24 * ((n : ℝ) - k) ^ 2) := hpt
          _ ≤ K1 / (3.24 * ((n : ℝ) - k) ^ 2) := div_le_div_of_nonneg_right h5 (by positivity)
          _ = K1 / 3.24 * (1 / ((n : ℝ) - k) ^ 2) := by rw [mul_one_div, div_div]
      · have hz : epsU P c k ^ 2 / (airyZero n - airyZero k) ^ 2 = 0 := by
          rw [hzero k (by omega)]
          simp
        rw [hz]
        exact mul_nonneg (div_nonneg hK1 (by norm_num)) (by positivity)
    calc ∑ k ∈ (Finset.Icc 2 L).erase n, epsU P c k ^ 2 / (airyZero n - airyZero k) ^ 2
        ≤ ∑ k ∈ (Finset.Icc 2 L).erase n, K1 / 3.24 * (1 / ((n : ℝ) - k) ^ 2) := Finset.sum_le_sum hper
      _ = K1 / 3.24 * ∑ k ∈ (Finset.Icc 2 L).erase n, 1 / ((n : ℝ) - k) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ K1 / 3.24 * ∑' j : ℤ, 1 / (j : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (nearB_sum_inv_sq n _) (div_nonneg hK1 (by norm_num))
      _ ≤ _ := by
          have h2 : 0 ≤ 2 * K1 / 3.24 := div_nonneg (mul_nonneg (by norm_num) hK1) (by norm_num)
          linarith
  · -- Case B: `n > 4 N_split`, so only the `≤ 2 N_split` sites contribute, each `≤ 4K/(3.24 n)`
    have hcase' : 4 * Nsplit P.toCutoffParams c < n := not_le.1 hcase
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn' : (n : ℝ) ≠ 0 := hn0.ne'
    have hNn : ((Nsplit P.toCutoffParams c : ℕ) : ℝ) / n ≤ 1 / 4 := by
      rw [div_le_iff₀ hn0]
      have h4 : ((4 * Nsplit P.toCutoffParams c : ℕ) : ℝ) < n := by exact_mod_cast hcase'
      push_cast at h4
      linarith
    have hper : ∀ k ∈ ((Finset.Icc 2 L).erase n).filter (fun k => k ≤ 2 * Nsplit P.toCutoffParams c),
        epsU P c k ^ 2 / (airyZero n - airyZero k) ^ 2 ≤ 4 * K1 / (3.24 * (n : ℝ)) := by
      intro k hkS
      obtain ⟨hkS1, hk2N⟩ := Finset.mem_filter.1 hkS
      obtain ⟨hkn, hk2⟩ := Finset.mem_erase.1 hkS1
      have hk2' : 2 ≤ k := (Finset.mem_Icc.1 hk2).1
      have hkn' : k < n := by omega
      have hpt := nearB_pair_term (by omega : 1 ≤ n) (by omega : 1 ≤ k) hkn (sq_nonneg (epsU P c k))
        (hsite k hk2')
      have hMn : ((max n k : ℕ) : ℝ) = (n : ℝ) := by
        rw [max_eq_left hkn'.le]
      rw [hMn] at hpt
      have hq1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
      have h3 := nearB_rpow_cube (n : ℝ) (Nat.cast_nonneg _)
      have hq2n : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 ≤ n := by
        nlinarith [mul_nonneg (sq_nonneg ((n : ℝ) ^ (1 / 3 : ℝ))) (sub_nonneg.2 hq1)]
      have hlq : lam c * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 ≤ n :=
        le_trans (mul_le_of_le_one_left (sq_nonneg _) hlam1) hq2n
      have hnum : K1 * lam c * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 ≤ K1 * n := by
        calc K1 * lam c * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2
            = K1 * (lam c * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2) := by ring
          _ ≤ K1 * n := mul_le_mul_of_nonneg_left hlq hK1
      have hA : (n : ℝ) / 2 ≤ (n : ℝ) - k := by
        have h1 : 2 * k ≤ n := by omega
        have h1' : (2 * (k : ℝ)) ≤ n := by exact_mod_cast h1
        linarith
      have hB0' : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
      have hx : (n : ℝ) ^ 2 / 4 ≤ ((n : ℝ) - k) ^ 2 := by
        calc (n : ℝ) ^ 2 / 4 = ((n : ℝ) / 2) ^ 2 := by ring
          _ ≤ ((n : ℝ) - k) ^ 2 := pow_le_pow_left₀ hB0' hA 2
      calc epsU P c k ^ 2 / (airyZero n - airyZero k) ^ 2
          ≤ K1 * lam c * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 / (3.24 * ((n : ℝ) - k) ^ 2) := hpt
        _ ≤ K1 * n / (3.24 * ((n : ℝ) - k) ^ 2) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ K1 * n / (3.24 * ((n : ℝ) ^ 2 / 4)) :=
            div_le_div_of_nonneg_left (mul_nonneg hK1 hn0.le)
              (mul_pos (by norm_num) (div_pos (pow_pos hn0 2) (by norm_num)))
              (mul_le_mul_of_nonneg_left hx (by norm_num))
        _ = 4 * K1 / (3.24 * (n : ℝ)) := by
            field_simp
    have hfilt : ∑ k ∈ (Finset.Icc 2 L).erase n, epsU P c k ^ 2 / (airyZero n - airyZero k) ^ 2 =
        ∑ k ∈ ((Finset.Icc 2 L).erase n).filter (fun k => k ≤ 2 * Nsplit P.toCutoffParams c),
          epsU P c k ^ 2 / (airyZero n - airyZero k) ^ 2 := by
      symm
      apply Finset.sum_filter_of_ne
      intro k _ hne
      by_contra h
      apply hne
      rw [hzero k (by omega)]
      simp
    have hcard : (((Finset.Icc 2 L).erase n).filter
        (fun k => k ≤ 2 * Nsplit P.toCutoffParams c)).card ≤ 2 * Nsplit P.toCutoffParams c := by
      calc _ ≤ (Finset.Icc 2 (2 * Nsplit P.toCutoffParams c)).card := by
            apply Finset.card_le_card
            intro k hk
            obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
            exact Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 (Finset.mem_erase.1 hk1).2).1, hk2⟩
        _ = 2 * Nsplit P.toCutoffParams c + 1 - 2 := Nat.card_Icc _ _
        _ ≤ 2 * Nsplit P.toCutoffParams c := by omega
    rw [hfilt]
    have hK0 : 0 ≤ 4 * K1 / (3.24 * (n : ℝ)) :=
      div_nonneg (mul_nonneg (by norm_num) hK1) (mul_nonneg (by norm_num) hn0.le)
    calc ∑ k ∈ ((Finset.Icc 2 L).erase n).filter (fun k => k ≤ 2 * Nsplit P.toCutoffParams c),
          epsU P c k ^ 2 / (airyZero n - airyZero k) ^ 2
        ≤ ∑ k ∈ ((Finset.Icc 2 L).erase n).filter (fun k => k ≤ 2 * Nsplit P.toCutoffParams c),
            4 * K1 / (3.24 * (n : ℝ)) := Finset.sum_le_sum hper
      _ = (((Finset.Icc 2 L).erase n).filter (fun k => k ≤ 2 * Nsplit P.toCutoffParams c)).card *
            (4 * K1 / (3.24 * (n : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (Nsplit P.toCutoffParams c : ℝ)) * (4 * K1 / (3.24 * (n : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ hK0
          exact_mod_cast hcard
      _ = (8 / 3.24) * K1 * ((Nsplit P.toCutoffParams c : ℝ) / n) := by
          field_simp
          ring
      _ ≤ (8 / 3.24) * K1 * (1 / 4) :=
          mul_le_mul_of_nonneg_left hNn (mul_nonneg (by norm_num) hK1)
      _ ≤ _ := by
          have h1 := mul_nonneg (div_nonneg hK1 (by norm_num : (0 : ℝ) ≤ 3.24)) hZ
          have e : (8 / 3.24 : ℝ) * K1 * (1 / 4) = 2 * K1 / 3.24 := by ring
          rw [e]
          linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.nearSite_B_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nearSite_B_bound

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **`nearSite_B_bound`: the comb constant of the near-site bound is uniformly bounded.**
For `P` with `ν_0 ≤ k_tip/10` and any `Ce`, there are `B0 ≥ 0` and `c1` such that for `c ≥ c1` with the E1 height
clauses `HeightHyps P Ce c`, and all `1 ≤ n ≤ L`, `∑_{k ∈ [2,L] ∖ {n}} ε_{k,u}²/(a_n - a_k)² ≤ B0`. -/
theorem nearSite_B_boundOf (D : UpperDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) (Ce : ℝ) :
    ∃ B0 c1 : ℝ, 0 ≤ B0 ∧ ∀ c : ℝ, c1 ≤ c → HeightHypsOf D P Ce c →
      ∀ n L : ℕ, 1 ≤ n → n ≤ L →
        ∑ k ∈ (Finset.Icc 2 L).erase n, UpperE8.epsUOf D P c k ^ 2 / (airyZero n - airyZero k) ^ 2 ≤ B0 := by
  obtain ⟨B, Kw, hB, hKw, c1t, hc1t, htd⟩ := tilde_derivsOf D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨Ks, hKs, c1s, hc1s, hsz⟩ := chiShOf_sizes D.toOuterStripDatum P.toCutoffParams
  obtain ⟨c1q, hc1q, hq⟩ := quantile_clausesOf D.toOuterStripDatum P.toCutoffParams
  have hkt := kTip_pos
  have hν0 := P.ν0_pos
  have hCe1 : (0 : ℝ) ≤ max Ce 1 := le_trans zero_le_one (le_max_right _ _)
  obtain ⟨K1, hK1def⟩ : ∃ K1 : ℝ, K1 = kappaComb ^ 2 * B ^ 2 * 16 ^ 2 * (25 / 4) * max Ce 1 := ⟨_, rfl⟩
  have hK1 : 0 ≤ K1 := by
    rw [hK1def]
    exact mul_nonneg (by positivity) hCe1
  have hZ : 0 ≤ ∑' j : ℤ, 1 / (j : ℝ) ^ 2 := tsum_nonneg fun j => by positivity
  refine ⟨K1 / 3.24 * (∑' j : ℤ, 1 / (j : ℝ) ^ 2) + 2 * K1 / 3.24,
    max (max (max c1t c1s) c1q) (max 1 (1 / kTip)), ?_, ?_⟩
  · have h1 := mul_nonneg (div_nonneg hK1 (by norm_num : (0 : ℝ) ≤ 3.24)) hZ
    have h2 : 0 ≤ 2 * K1 / 3.24 := div_nonneg (mul_nonneg (by norm_num) hK1) (by norm_num)
    linarith
  intro c hc hH n L hn hnL
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcT, hcS⟩, hcQ⟩, hc1, hcinv⟩ := hc
  have hc0 : 0 < c := by linarith
  have hkc : 1 ≤ kTip * c := by
    have h := (div_le_iff₀ hkt).1 hcinv
    rw [mul_comm]
    exact h
  obtain ⟨hH1, hH2, hH3⟩ := hH
  have hNle : ((Nsplit P.toCutoffParams c : ℕ) : ℝ) ≤ P.ν0 * c :=
    Nat.floor_le (mul_nonneg hν0.le hc0.le)
  have hN2c : ((Nsplit P.toCutoffParams c : ℕ) : ℝ) ≤ kTip / 10 * c := by
    have := mul_le_mul_of_nonneg_right hν hc0.le
    linarith
  have hkc0 : 0 ≤ kTip * c := (mul_pos hkt hc0).le
  have hkN : ∀ j : ℕ, j ≤ 2 * Nsplit P.toCutoffParams c → (j : ℝ) ≤ kTip / 4 * c := by
    intro j hj
    have : (j : ℝ) ≤ 2 * ((Nsplit P.toCutoffParams c : ℕ) : ℝ) := by exact_mod_cast hj
    nlinarith
  have hlam0 : 0 < lam c := lam_pos' hc0
  have hlam3 : lam c ^ 3 = 1 / (kTip * c) ^ 2 := lambdaComb_cube hc0
  have hlam1 : lam c ≤ 1 := by
    have h3 : lam c ^ 3 ≤ 1 := by
      rw [hlam3, div_le_one (pow_pos (mul_pos hkt hc0) 2)]
      nlinarith
    exact (pow_le_one_iff_of_nonneg hlam0.le (by norm_num)).1 h3
  obtain ⟨t1, t2, t3, hch, hwin, hat⟩ := htd c hcT
  have hzero : ∀ k : ℕ, 2 * Nsplit P.toCutoffParams c < k → UpperE8.epsUOf D P c k = 0 := by
    intro k hk
    unfold UpperE8.epsUOf
    split_ifs with h
    · exfalso
      have := h.2
      omega
    · rfl
  have hN2 : ∀ j : ℕ, j ≤ 2 * Nsplit P.toCutoffParams c →
      (j : ℝ) ≤ 2 * ((Nsplit P.toCutoffParams c : ℕ) : ℝ) := fun j hj => by exact_mod_cast hj
  have hderiv : ∀ j : ℕ, 2 ≤ j → j ≤ 2 * Nsplit P.toCutoffParams c →
      |deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ))| ≤ B / lam c := by
    intro j hj hj2
    have hx := hat (j : ℝ) (by exact_mod_cast (by omega : 1 ≤ j)) (hN2 j hj2)
    have hxi : xiStar < chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ) := by
      have : 0 < Kw / c := div_pos (by linarith) hc0
      linarith [hx.1]
    have hd : HasDerivAt (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c)
        (t1 (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) / lam c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) :=
      (hch _ hxi).1.div_const (lam c)
    rw [hd.deriv, abs_div, abs_of_pos hlam0]
    exact div_le_div_of_nonneg_right (hwin _ hx.1 hx.2.1).2.1 hlam0.le
  have hr : ∀ j : ℕ, 2 ≤ j → j ≤ 2 * Nsplit P.toCutoffParams c →
      xiStar < chiShOf D.toOuterStripDatum P.toCutoffParams c (j : ℝ) ∧
        chiShOf D.toOuterStripDatum P.toCutoffParams c (j : ℝ) - xiStar ≤ 5 / 2 * epsA c (j : ℝ) := by
    intro j hj hj2
    have h := hsz c hcS (j : ℝ) (by exact_mod_cast (by omega : 1 ≤ j)) (hkN j hj2)
    exact ⟨h.1, h.2.2.1⟩
  have hM : ∀ j : ℕ, 1 ≤ j → 1 / (deriv (McOf D.toOuterStripDatum P.toCutoffParams c) (chiShOf D.toOuterStripDatum P.toCutoffParams c (j : ℝ)) *
      (chiShOf D.toOuterStripDatum P.toCutoffParams c (j : ℝ) - xiStar)) ≤ 16 / (j : ℝ) := fun j hj =>
    (hq c hcQ (j : ℝ) (by exact_mod_cast hj)).2.2.2.2.1
  have heps : ∀ j : ℕ, 2 ≤ j → 0 ≤ epsPrimeOf D P c j := fun j hj => (hH1 j hj).2.2.1
  have heta : ∀ j : ℕ, 2 ≤ j → j ≤ 2 * Nsplit P.toCutoffParams c →
      etaOf D P c j ^ 2 ≤ max Ce 1 * lam c * (j : ℝ) ^ (2 / 3 : ℝ) := by
    intro j hj hj2
    have hr1 : (1 : ℝ) ≤ max Ce 1 := le_max_right _ _
    have hp1 : (1 : ℝ) ≤ (j : ℝ) ^ (2 / 3 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ j)) (by norm_num)
    have hp0 : (0 : ℝ) ≤ (j : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    by_cases hn0 : P.n0 < j
    · have h1 := hH2 j hn0 hj2
      have h2 : Ce * lam c * (j : ℝ) ^ (2 / 3 : ℝ) ≤ max Ce 1 * lam c * (j : ℝ) ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hlam0.le) hp0
      linarith
    · have h1 := hH3 j hj (not_lt.1 hn0)
      have h3 : 1 ≤ max Ce 1 * (j : ℝ) ^ (2 / 3 : ℝ) := by nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 hlam0.le
      nlinarith
  have hsite : ∀ k : ℕ, 2 ≤ k → UpperE8.epsUOf D P c k ^ 2 ≤ K1 * lam c := fun k hk => by
    rw [hK1def]
    exact eps_sq_boundOf D P hc0 (B := B) (C5 := 16) (Ce := max Ce 1) hCe1 hderiv hr hM heps heta k hk
  by_cases hcase : n ≤ 4 * Nsplit P.toCutoffParams c
  · -- Case A: `n ≤ 4 N_split`, so `λ q² ≤ 1` on every site
    have hper : ∀ k ∈ (Finset.Icc 2 L).erase n,
        UpperE8.epsUOf D P c k ^ 2 / (airyZero n - airyZero k) ^ 2 ≤ K1 / 3.24 * (1 / ((n : ℝ) - k) ^ 2) := by
      intro k hkS
      obtain ⟨hkn, hk2⟩ := Finset.mem_erase.1 hkS
      have hk2' : 2 ≤ k := (Finset.mem_Icc.1 hk2).1
      by_cases hkN2 : k ≤ 2 * Nsplit P.toCutoffParams c
      · have hpt := nearB_pair_term (by omega : 1 ≤ n) (by omega : 1 ≤ k) hkn (sq_nonneg (UpperE8.epsUOf D P c k))
          (hsite k hk2')
        have hMle : ((max n k : ℕ) : ℝ) ≤ kTip * c := by
          have h1 : max n k ≤ 4 * Nsplit P.toCutoffParams c := by omega
          have h2 : ((max n k : ℕ) : ℝ) ≤ 4 * ((Nsplit P.toCutoffParams c : ℕ) : ℝ) := by
            exact_mod_cast h1
          nlinarith
        have hyq := nearB_cube_le (l := lam c) (q := ((max n k : ℕ) : ℝ) ^ (1 / 3 : ℝ))
          (M := ((max n k : ℕ) : ℝ)) hlam0.le
          (nearB_rpow_cube _ (Nat.cast_nonneg _)) (by
            rw [hlam3, div_mul_eq_mul_div, div_le_one (pow_pos (mul_pos hkt hc0) 2), one_mul]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) hMle 2)
        have h5 : K1 * lam c * (((max n k : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ^ 2 ≤ K1 := by
          calc K1 * lam c * (((max n k : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ^ 2
              = K1 * (lam c * (((max n k : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ^ 2) := by ring
            _ ≤ K1 * 1 := mul_le_mul_of_nonneg_left hyq hK1
            _ = K1 := mul_one K1
        calc UpperE8.epsUOf D P c k ^ 2 / (airyZero n - airyZero k) ^ 2
            ≤ K1 * lam c * (((max n k : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ^ 2 / (3.24 * ((n : ℝ) - k) ^ 2) := hpt
          _ ≤ K1 / (3.24 * ((n : ℝ) - k) ^ 2) := div_le_div_of_nonneg_right h5 (by positivity)
          _ = K1 / 3.24 * (1 / ((n : ℝ) - k) ^ 2) := by rw [mul_one_div, div_div]
      · have hz : UpperE8.epsUOf D P c k ^ 2 / (airyZero n - airyZero k) ^ 2 = 0 := by
          rw [hzero k (by omega)]
          simp
        rw [hz]
        exact mul_nonneg (div_nonneg hK1 (by norm_num)) (by positivity)
    calc ∑ k ∈ (Finset.Icc 2 L).erase n, UpperE8.epsUOf D P c k ^ 2 / (airyZero n - airyZero k) ^ 2
        ≤ ∑ k ∈ (Finset.Icc 2 L).erase n, K1 / 3.24 * (1 / ((n : ℝ) - k) ^ 2) := Finset.sum_le_sum hper
      _ = K1 / 3.24 * ∑ k ∈ (Finset.Icc 2 L).erase n, 1 / ((n : ℝ) - k) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ K1 / 3.24 * ∑' j : ℤ, 1 / (j : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (nearB_sum_inv_sq n _) (div_nonneg hK1 (by norm_num))
      _ ≤ _ := by
          have h2 : 0 ≤ 2 * K1 / 3.24 := div_nonneg (mul_nonneg (by norm_num) hK1) (by norm_num)
          linarith
  · -- Case B: `n > 4 N_split`, so only the `≤ 2 N_split` sites contribute, each `≤ 4K/(3.24 n)`
    have hcase' : 4 * Nsplit P.toCutoffParams c < n := not_le.1 hcase
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn' : (n : ℝ) ≠ 0 := hn0.ne'
    have hNn : ((Nsplit P.toCutoffParams c : ℕ) : ℝ) / n ≤ 1 / 4 := by
      rw [div_le_iff₀ hn0]
      have h4 : ((4 * Nsplit P.toCutoffParams c : ℕ) : ℝ) < n := by exact_mod_cast hcase'
      push_cast at h4
      linarith
    have hper : ∀ k ∈ ((Finset.Icc 2 L).erase n).filter (fun k => k ≤ 2 * Nsplit P.toCutoffParams c),
        UpperE8.epsUOf D P c k ^ 2 / (airyZero n - airyZero k) ^ 2 ≤ 4 * K1 / (3.24 * (n : ℝ)) := by
      intro k hkS
      obtain ⟨hkS1, hk2N⟩ := Finset.mem_filter.1 hkS
      obtain ⟨hkn, hk2⟩ := Finset.mem_erase.1 hkS1
      have hk2' : 2 ≤ k := (Finset.mem_Icc.1 hk2).1
      have hkn' : k < n := by omega
      have hpt := nearB_pair_term (by omega : 1 ≤ n) (by omega : 1 ≤ k) hkn (sq_nonneg (UpperE8.epsUOf D P c k))
        (hsite k hk2')
      have hMn : ((max n k : ℕ) : ℝ) = (n : ℝ) := by
        rw [max_eq_left hkn'.le]
      rw [hMn] at hpt
      have hq1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
      have h3 := nearB_rpow_cube (n : ℝ) (Nat.cast_nonneg _)
      have hq2n : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 ≤ n := by
        nlinarith [mul_nonneg (sq_nonneg ((n : ℝ) ^ (1 / 3 : ℝ))) (sub_nonneg.2 hq1)]
      have hlq : lam c * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 ≤ n :=
        le_trans (mul_le_of_le_one_left (sq_nonneg _) hlam1) hq2n
      have hnum : K1 * lam c * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 ≤ K1 * n := by
        calc K1 * lam c * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2
            = K1 * (lam c * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2) := by ring
          _ ≤ K1 * n := mul_le_mul_of_nonneg_left hlq hK1
      have hA : (n : ℝ) / 2 ≤ (n : ℝ) - k := by
        have h1 : 2 * k ≤ n := by omega
        have h1' : (2 * (k : ℝ)) ≤ n := by exact_mod_cast h1
        linarith
      have hB0' : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
      have hx : (n : ℝ) ^ 2 / 4 ≤ ((n : ℝ) - k) ^ 2 := by
        calc (n : ℝ) ^ 2 / 4 = ((n : ℝ) / 2) ^ 2 := by ring
          _ ≤ ((n : ℝ) - k) ^ 2 := pow_le_pow_left₀ hB0' hA 2
      calc UpperE8.epsUOf D P c k ^ 2 / (airyZero n - airyZero k) ^ 2
          ≤ K1 * lam c * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 / (3.24 * ((n : ℝ) - k) ^ 2) := hpt
        _ ≤ K1 * n / (3.24 * ((n : ℝ) - k) ^ 2) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ K1 * n / (3.24 * ((n : ℝ) ^ 2 / 4)) :=
            div_le_div_of_nonneg_left (mul_nonneg hK1 hn0.le)
              (mul_pos (by norm_num) (div_pos (pow_pos hn0 2) (by norm_num)))
              (mul_le_mul_of_nonneg_left hx (by norm_num))
        _ = 4 * K1 / (3.24 * (n : ℝ)) := by
            field_simp
    have hfilt : ∑ k ∈ (Finset.Icc 2 L).erase n, UpperE8.epsUOf D P c k ^ 2 / (airyZero n - airyZero k) ^ 2 =
        ∑ k ∈ ((Finset.Icc 2 L).erase n).filter (fun k => k ≤ 2 * Nsplit P.toCutoffParams c),
          UpperE8.epsUOf D P c k ^ 2 / (airyZero n - airyZero k) ^ 2 := by
      symm
      apply Finset.sum_filter_of_ne
      intro k _ hne
      by_contra h
      apply hne
      rw [hzero k (by omega)]
      simp
    have hcard : (((Finset.Icc 2 L).erase n).filter
        (fun k => k ≤ 2 * Nsplit P.toCutoffParams c)).card ≤ 2 * Nsplit P.toCutoffParams c := by
      calc _ ≤ (Finset.Icc 2 (2 * Nsplit P.toCutoffParams c)).card := by
            apply Finset.card_le_card
            intro k hk
            obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
            exact Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 (Finset.mem_erase.1 hk1).2).1, hk2⟩
        _ = 2 * Nsplit P.toCutoffParams c + 1 - 2 := Nat.card_Icc _ _
        _ ≤ 2 * Nsplit P.toCutoffParams c := by omega
    rw [hfilt]
    have hK0 : 0 ≤ 4 * K1 / (3.24 * (n : ℝ)) :=
      div_nonneg (mul_nonneg (by norm_num) hK1) (mul_nonneg (by norm_num) hn0.le)
    calc ∑ k ∈ ((Finset.Icc 2 L).erase n).filter (fun k => k ≤ 2 * Nsplit P.toCutoffParams c),
          UpperE8.epsUOf D P c k ^ 2 / (airyZero n - airyZero k) ^ 2
        ≤ ∑ k ∈ ((Finset.Icc 2 L).erase n).filter (fun k => k ≤ 2 * Nsplit P.toCutoffParams c),
            4 * K1 / (3.24 * (n : ℝ)) := Finset.sum_le_sum hper
      _ = (((Finset.Icc 2 L).erase n).filter (fun k => k ≤ 2 * Nsplit P.toCutoffParams c)).card *
            (4 * K1 / (3.24 * (n : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (Nsplit P.toCutoffParams c : ℝ)) * (4 * K1 / (3.24 * (n : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ hK0
          exact_mod_cast hcard
      _ = (8 / 3.24) * K1 * ((Nsplit P.toCutoffParams c : ℝ) / n) := by
          field_simp
          ring
      _ ≤ (8 / 3.24) * K1 * (1 / 4) :=
          mul_le_mul_of_nonneg_left hNn (mul_nonneg (by norm_num) hK1)
      _ ≤ _ := by
          have h1 := mul_nonneg (div_nonneg hK1 (by norm_num : (0 : ℝ) ≤ 3.24)) hZ
          have e : (8 / 3.24 : ℝ) * K1 * (1 / 4) = 2 * K1 / 3.24 := by ring
          rw [e]
          linarith


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.nearSite_B_boundOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nearSite_B_boundOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
