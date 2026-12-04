module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6OutSum
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6HoleIdx
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6HoleStitch
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6LogSumm
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Low

/-!
# FIVE-U package E6, step S8 (N1b): the width-correction series against the hole pair sum

For widths `e_k` with `e_k = 0` (`k ≤ N/2`), `e_k² ≤ 4 xj1(k)²` (`k > N/2`) and, in the window `[n-j, n+j]` (`j = ⌊c/log c⌋`),
`e_k² = cmbW_k (1 + θ_k)`:
* the weighted series `e_{k+2}²/(1 + (x - χ̃_{k+2})²)` is summable (hypothesis `he2` of `log_comb_decomp`);
* `|∑'_k (log Q_{k+2} - 2 F_{k+2}) - holePair P c x n j θ| ≤ K log c/c + 2|θ_n|`.
Outside the window the terms are `≤ C e²/d²` (`tau_pt`) and are summed by `out_sum`; inside, `log Q - 2F = log(1 + e²/d²) + O(e²)`
and the window sum is `holePair` (`hole_reindex`), the centre node costing `2|θ_n|` (`log_ratio_close`).  Class: proved.
-/

@[expose] public section

open Set Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap.Upper.Comb UpperDesign UpperE1

theorem width_corrOf (D : OuterStrip.OuterTipDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ K Kq : ℝ, 0 ≤ K ∧ 0 ≤ Kq ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar < x → ∀ n : ℕ, (Nsplit P.toCutoffParams c : ℝ) ≤ n →
      chiTildeOf D P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTildeOf D P.toCutoffParams c ((n : ℝ) + 1 / 2) →
      ∀ (e : ℕ → ℝ) (θ : ℝ → ℝ) (S : ℝ),
        (∀ k : ℕ, k < Nsplit P.toCutoffParams c / 2 + 1 → |e k| ≤ 1 / 8) →
        ∑ k ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c / 2),
          e k ^ 2 / (x - chiTildeOf D P.toCutoffParams c (k : ℝ)) ^ 2 ≤ S →
        ∑ k ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c / 2),
          e k ^ 2 / (1 + (x - chiTildeOf D P.toCutoffParams c (k : ℝ)) ^ 2) ≤ S →
        (∀ k : ℕ, Nsplit P.toCutoffParams c / 2 + 1 ≤ k → e k ^ 2 ≤ 4 * xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) ^ 2) →
        (∀ k : ℕ, n - ⌊c / Real.log c⌋₊ ≤ k → k ≤ n + ⌊c / Real.log c⌋₊ →
          e k ^ 2 = cmbWOf D P c (k : ℝ) * (1 + θ (k : ℝ))) →
        |θ (n : ℝ)| ≤ 1 / 2 →
        (∀ k : ℕ, x ≠ chiTildeOf D P.toCutoffParams c ((k + 2 : ℕ) : ℝ)) →
        Summable (fun k : ℕ => e (k + 2) ^ 2 / (1 + (x - chiTildeOf D P.toCutoffParams c ((k + 2 : ℕ) : ℝ)) ^ 2)) ∧
        |∑' k : ℕ, (Real.log (blaschkePairQ (chiTildeOf D P.toCutoffParams c ((k + 2 : ℕ) : ℝ)) (e (k + 2)) x) -
            2 * realLogT x (chiTildeOf D P.toCutoffParams c ((k + 2 : ℕ) : ℝ))) -
          holePairOf D P c x n ⌊c / Real.log c⌋₊ θ| ≤ K * (Real.log c / c) + 2 * |θ (n : ℝ)| + Kq * S := by
  obtain ⟨C0, c1h, hC0, hc1h, hhyp⟩ := hole_hypsOf D P0 hν
  obtain ⟨B, c1t, hB, hc1t, htail⟩ := tailHyp_chiTildeOf D P0 hν
  obtain ⟨b, amin, c1l, hb, ha, hc1l, hlow⟩ := lowerHyp_chiTildeOf D P0 hν
  obtain ⟨A, c1z, hA, hc1z, hsize⟩ := s1_size_lowOf D P0 hν
  obtain ⟨Cq, hCq, hQ⟩ := pairQ_log_corr_w xiStar_pos
  have hν0 : 0 < P0.ν0 := P0.ν0_pos
  set KO : ℝ := outK C0 B b with hKO
  have hKO0 : 0 ≤ KO := outK_nonneg _ _ _
  set Kc : ℝ := (1 + Cq) * 16 * KO * (4 + 10 / P0.ν0) + 48 * Cq * A ^ 2 with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  refine ⟨Kc, 1 + Cq, hKc0, by positivity, fun P hP => ?_⟩
  subst hP
  refine ⟨max (max (max c1h c1t) (max c1l c1z)) (max (max (20 / P.ν0) (4 * amin / P.ν0))
    (max (4 * 68 ^ 2 + 2) (max (Real.exp (8 / P.ν0)) (max (32 * A + 1) 3)))),
    le_trans hc1h (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)), ?_⟩
  intro c hc x hx n hnN hx1 hx2 e θ S hE0 hS1 hS2 hE1 hE3 hθn hne
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hch, hct⟩, hcl, hcz⟩, ⟨hc12, hcam⟩, hc68, hcexp, hcA, hc3⟩ := hc
  set P0 := P.toCutoffParams with hP0
  set s : ℝ → ℝ := chiTildeOf D P0 c with hsdef
  set s1 : ℝ → ℝ := deriv s with hs1def
  have hc0 : 0 < c := by linarith
  have hc1 : 1 < c := by linarith
  have hlogc : 1 ≤ Real.log c := (Real.le_log_iff_exp_le hc0).mpr (by linarith [Real.exp_one_lt_d9])
  have hlog0 : 0 < Real.log c := by linarith
  set T : ℝ := Real.log c / c with hT
  have h1c : 1 / c ≤ T := div_le_div_of_nonneg_right hlogc hc0.le
  have hT0 : 0 ≤ T := by positivity
  -- sizes of `N`, `n`, `klow`, `j`
  have h2c : 2 / P.ν0 ≤ c := le_trans (div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 20) hν0.le) hc12
  have hNge := nsplit_ge P0 h2c
  set N : ℕ := Nsplit P0 c with hN
  have hnn : P.ν0 * c / 2 ≤ (n : ℝ) := le_trans hNge.2 hnN
  have hn6 : (6 : ℝ) ≤ n := by
    have := (div_le_iff₀ hν0).mp hc12
    linarith
  have hnam : 2 * amin ≤ (n : ℝ) := by
    have := (div_le_iff₀ hν0).mp hcam
    linarith
  set klow : ℕ := N / 2 + 1 with hklow
  have hkl1 : ((N : ℝ) - 1) / 2 + 1 ≤ klow := by
    have : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : N ≤ 2 * (N / 2) + 1)
    rw [hklow]; push_cast; linarith
  have hkl2 : ((klow : ℝ)) ≤ (N : ℝ) / 2 + 1 := by
    have : (2 * (N / 2) : ℕ) ≤ N := by omega
    have : 2 * ((N / 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast this
    rw [hklow]; push_cast; linarith
  have hνc : 20 ≤ P.ν0 * c := by have := (div_le_iff₀ hν0).mp hc12; linarith
  have hklow4 : P.ν0 * c / 4 ≤ (klow : ℝ) := by nlinarith only [hkl1, hNge.2, hνc]
  have hklam : amin ≤ (klow : ℝ) := by
    have := (div_le_iff₀ hν0).mp hcam
    nlinarith only [hklow4, this]
  have hk2 : 2 ≤ klow := by
    have : (2 : ℝ) ≤ klow := by nlinarith only [hklow4, hνc]
    exact_mod_cast this
  have hk2r : (2 : ℝ) ≤ klow := by exact_mod_cast hk2
  have hkm1 : P.ν0 * c / 8 ≤ (klow : ℝ) - 1 := by nlinarith only [hkl1, hNge.2, hνc]
  set j : ℕ := ⌊c / Real.log c⌋₊ with hj
  have hcl68 : (68 : ℝ) ≤ c / Real.log c := div_log_ge_of (by norm_num) hc68
  have hj68 : (68 : ℝ) ≤ j := by
    have : 68 ≤ j := Nat.le_floor (by exact_mod_cast hcl68)
    exact_mod_cast this
  have hjle : (j : ℝ) ≤ c / Real.log c := Nat.floor_le (by positivity)
  have hj0 : (0 : ℝ) < j := by linarith
  have hj1 : 1 ≤ j := by exact_mod_cast (by linarith : (1 : ℝ) ≤ j)
  have hjT : 1 / (j : ℝ) ≤ 2 * T := by
    have := floor_inv_le (show 1 ≤ c / Real.log c by linarith)
    calc 1 / (j : ℝ) ≤ 2 / (c / Real.log c) := this
      _ = 2 * T := by rw [hT]; field_simp
  have hjn : (j : ℝ) ≤ P.ν0 * c / 8 := by
    have h8 : 8 / P.ν0 ≤ Real.log c := (Real.le_log_iff_exp_le hc0).mpr hcexp
    have : c / Real.log c ≤ P.ν0 * c / 8 := by
      rw [div_le_iff₀ hlog0]
      have : 8 ≤ Real.log c * P.ν0 := by rwa [div_le_iff₀ hν0] at h8
      nlinarith only [this, hc0]
    linarith
  have hkn : klow ≤ n - j := by
    have : (klow : ℝ) + j + 1 ≤ n := by nlinarith only [hkl2, hNge.2, hnN, hjn, hνc, hn6, hnn]
    have : klow + j + 1 ≤ n := by exact_mod_cast this
    omega
  have hjn1 : j + 1 ≤ n := by omega
  -- the instances
  obtain ⟨hscale, -⟩ := hhyp P rfl c hch
  have htl := htail c hct
  have hll := hlow c hcl
  have hsz : ∀ k : ℕ, klow ≤ k → xj1Of D.toOuterStripDatum P0 c (k : ℝ) / 2 ≤ s1 (k : ℝ) ∧ s1 (k : ℝ) ≤ A / c ∧ 0 < xj1Of D.toOuterStripDatum P0 c (k : ℝ) := by
    intro k hk
    have hk' : P.ν0 * c / 4 ≤ (k : ℝ) := hklow4.trans (by exact_mod_cast hk)
    obtain ⟨h0, h1, -, h3, -⟩ := hsize c hcz (k : ℝ) hk'
    exact ⟨h1, h3, h0⟩
  have he16 : ∀ k : ℕ, klow ≤ k → e k ^ 2 ≤ 16 * s1 (k : ℝ) ^ 2 := by
    intro k hk
    obtain ⟨h1, -, h0⟩ := hsz k hk
    have h2 := hE1 k hk
    have h3 : xj1Of D.toOuterStripDatum P0 c (k : ℝ) ≤ 2 * s1 (k : ℝ) := by linarith
    have h4 : xj1Of D.toOuterStripDatum P0 c (k : ℝ) ^ 2 ≤ (2 * s1 (k : ℝ)) ^ 2 := pow_le_pow_left₀ h0.le h3 2
    nlinarith only [h2, h4]
  have hAc : A / c ≤ 1 / 32 := by
    rw [div_le_iff₀ hc0]; linarith
  have he8 : ∀ k : ℕ, |e k| ≤ 1 / 8 := by
    intro k
    by_cases hk : k < klow
    · exact hE0 k hk
    · have hk' := not_lt.mp hk
      obtain ⟨h1, h2, h0⟩ := hsz k hk'
      have hs1p : 0 ≤ s1 (k : ℝ) := by linarith
      have h3 : s1 (k : ℝ) ≤ 1 / 32 := h2.trans hAc
      have h4 := he16 k hk'
      refine abs_le_of_sq_le_sq ?_ (by norm_num)
      nlinarith only [h4, h3, hs1p]
  have hne' : ∀ k : ℕ, 2 ≤ k → x ≠ s (k : ℝ) := by
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    exact hne k'
  have hxd : ∀ k : ℕ, 2 ≤ k → 0 < (x - s (k : ℝ)) ^ 2 := fun k hk => by
    have := sub_ne_zero.mpr (hne' k hk)
    positivity
  -- the out-of-window series
  obtain ⟨hL, hRs, hRb⟩ := out_sum hscale htl hll hb ha hx n j hn6 hnam hx1 hx2 hj1
  have hLb := hL klow hk2 hklam hjn1
  set g : ℕ → ℝ := fun k => s1 (k : ℝ) ^ 2 / (s (k : ℝ) - x) ^ 2 with hg
  have hgnn : ∀ k, 0 ≤ g k := fun k => by simp only [hg]; positivity
  have hgR : ∀ m : ℕ, g (n + j + 1 + m) = s1 ((n : ℝ) + j + 1 + m) ^ 2 / (s ((n : ℝ) + j + 1 + m) - x) ^ 2 := by
    intro m; simp only [hg]; push_cast; rfl
  set f : ℕ → ℝ := fun k => e k ^ 2 / (1 + (x - s (k : ℝ)) ^ 2) with hf
  have hfg : ∀ k : ℕ, klow ≤ k → f k ≤ 16 * g k := by
    intro k hk
    have hd := hxd k (le_trans hk2 hk)
    have e1 : (x - s (k : ℝ)) ^ 2 = (s (k : ℝ) - x) ^ 2 := by ring
    simp only [hf, hg]
    calc e k ^ 2 / (1 + (x - s (k : ℝ)) ^ 2) ≤ e k ^ 2 / (x - s (k : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg _) hd (by linarith)
      _ ≤ 16 * s1 (k : ℝ) ^ 2 / (x - s (k : ℝ)) ^ 2 := div_le_div_of_nonneg_right (he16 k hk) hd.le
      _ = 16 * (s1 (k : ℝ) ^ 2 / (s (k : ℝ) - x) ^ 2) := by rw [e1]; ring
  have hfnn : ∀ k, 0 ≤ f k := fun k => by simp only [hf]; positivity
  have hfsum : Summable f := by
    refine (summable_nat_add_iff (n + j + 1)).mp ?_
    refine Summable.of_nonneg_of_le (fun m => hfnn _) (fun m => ?_) (hRs.mul_left 16)
    have h1 := hfg (m + (n + j + 1)) (by omega)
    have e1 : n + j + 1 + m = m + (n + j + 1) := by ring
    rw [← hgR m, e1]
    exact h1
  have he2 : Summable fun k : ℕ => f (k + 2) := (summable_nat_add_iff 2).mpr hfsum
  refine ⟨he2, ?_⟩
  -- the terms `τ`
  set τ : ℕ → ℝ := fun k => Real.log (blaschkePairQ (s (k : ℝ)) (e k) x) - 2 * realLogT x (s (k : ℝ)) with hτdef
  obtain ⟨-, hsQ⟩ := pairQ_summable_wOf D xiStar_pos P0 hc0 e he8 hx.le he2 hne
  have hF := summable_realLogT_chiTildeOf D P0 hc0 (show 0 ≤ x by linarith [xiStar_pos])
  have hτ : Summable fun k : ℕ => τ (k + 2) := hsQ.sub (hF.mul_left 2)
  have hbd : ∀ k : ℕ, 2 ≤ k → |τ k - Real.log (1 + e k ^ 2 / (x - s (k : ℝ)) ^ 2)| ≤
      Cq * (e k ^ 2 / (1 + (x - s (k : ℝ)) ^ 2)) := fun k hk =>
    (hQ (s (k : ℝ)) (e k) x (chiTildeOf_nn D P0 c _) hx.le (hne' k hk) (he8 k)).2
  have hsmall : |∑ k ∈ Finset.Icc 2 (klow - 1), τ k| ≤ (1 + Cq) * S := by
    have hIcc : Finset.Icc 2 (klow - 1) = Finset.Icc 2 (N / 2) := by rw [hklow]; rfl
    rw [hIcc]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ k ∈ Finset.Icc 2 (N / 2), |τ k| ≤ e k ^ 2 / (x - s (k : ℝ)) ^ 2 +
        Cq * (e k ^ 2 / (1 + (x - s (k : ℝ)) ^ 2)) := by
      intro k hk
      have hk2' : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have h := hbd k hk2'
      have hy : 0 ≤ e k ^ 2 / (x - s (k : ℝ)) ^ 2 := by positivity
      have hl1 : Real.log (1 + e k ^ 2 / (x - s (k : ℝ)) ^ 2) ≤ e k ^ 2 / (x - s (k : ℝ)) ^ 2 := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + e k ^ 2 / (x - s (k : ℝ)) ^ 2 by positivity)
        linarith
      have hl0 : 0 ≤ Real.log (1 + e k ^ 2 / (x - s (k : ℝ)) ^ 2) := Real.log_nonneg (by linarith)
      have h' := abs_le.mp h
      rw [abs_le]
      constructor <;> linarith only [h'.1, h'.2, hl1, hl0]
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left hS2 hCq
    nlinarith only [hS1, this]
  have htau_out : ∀ k : ℕ, klow ≤ k → |τ k| ≤ (1 + Cq) * 16 * g k := by
    intro k hk
    have hk2' := le_trans hk2 hk
    have h := hbd k hk2'
    have e1 : (x - s (k : ℝ)) ^ 2 = (s (k : ℝ) - x) ^ 2 := by ring
    have := tau_pt (L := Real.log (blaschkePairQ (s (k : ℝ)) (e k) x)) (F := realLogT x (s (k : ℝ))) (S := s1 (k : ℝ))
      hCq (sub_ne_zero.mpr (hne' k hk2')) h (he16 k hk)
    rw [e1] at this
    exact this
  have hsplit := tau_split' hτ (n := n) (j := j) (klow := klow) hk2 hkn hjn1
  have hCc : 0 ≤ (1 + Cq) * 16 := by positivity
  -- the left block
  have hLabs : |∑ k ∈ Finset.Icc klow (n - j - 1), τ k| ≤
      (1 + Cq) * 16 * (KO * (1 / (j : ℝ) + 1 / ((klow : ℝ) - 1))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun k hk => htau_out k (by simp only [Finset.mem_Icc] at hk; exact hk.1))).trans ?_
    rw [← Finset.mul_sum]
    have hLb' : ∑ k ∈ Finset.Icc klow (n - j - 1), g k ≤ KO * (1 / (j : ℝ) + 1 / ((klow : ℝ) - 1)) := hLb
    exact mul_le_mul_of_nonneg_left hLb' hCc
  -- the right block
  have hRabs : |∑' m : ℕ, τ (n + j + 1 + m)| ≤ (1 + Cq) * 16 * (KO * (1 / (j : ℝ) + 1 / (n : ℝ))) := by
    have hfun : (fun m : ℕ => g (n + j + 1 + m)) =
        fun m : ℕ => s1 ((n : ℝ) + j + 1 + m) ^ 2 / (s ((n : ℝ) + j + 1 + m) - x) ^ 2 := funext hgR
    have hRs' : HasSum (fun m : ℕ => g (n + j + 1 + m))
        (∑' m : ℕ, s1 ((n : ℝ) + j + 1 + m) ^ 2 / (s ((n : ℝ) + j + 1 + m) - x) ^ 2) := by
      rw [hfun]; exact hRs.hasSum
    have := tsum_of_norm_bounded (hRs'.mul_left ((1 + Cq) * 16)) (f := fun m : ℕ => τ (n + j + 1 + m))
      (fun m => by rw [Real.norm_eq_abs]; exact htau_out _ (by omega))
    rw [Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left hRb hCc)
  -- the window
  set Ak : ℕ → ℝ := fun k => Real.log (1 + e k ^ 2 / (x - s (k : ℝ)) ^ 2) with hAk
  have hrem : ∀ k ∈ Finset.Icc (n - j) (n + j), |τ k - Ak k| ≤ 16 * Cq * (A / c) ^ 2 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk2' : 2 ≤ k := by omega
    have hkl : klow ≤ k := by omega
    have h1 := hbd k hk2'
    obtain ⟨h2, h3, h0⟩ := hsz k hkl
    have hs1p : 0 ≤ s1 (k : ℝ) := by linarith
    have h4 : e k ^ 2 / (1 + (x - s (k : ℝ)) ^ 2) ≤ 16 * (A / c) ^ 2 := by
      have hd : 1 ≤ 1 + (x - s (k : ℝ)) ^ 2 := by nlinarith only [sq_nonneg (x - s (k : ℝ))]
      calc e k ^ 2 / (1 + (x - s (k : ℝ)) ^ 2) ≤ e k ^ 2 / 1 :=
            div_le_div_of_nonneg_left (sq_nonneg _) one_pos hd
        _ ≤ 16 * s1 (k : ℝ) ^ 2 := by rw [div_one]; exact he16 k hkl
        _ ≤ 16 * (A / c) ^ 2 := by
            have := pow_le_pow_left₀ hs1p h3 2
            linarith
    have := mul_le_mul_of_nonneg_left h4 hCq
    simp only [hτdef, hAk] at h1 ⊢
    nlinarith only [h1, this]
  have hHrem : |∑ k ∈ Finset.Icc (n - j) (n + j), (τ k - Ak k)| ≤ (3 * j) * (16 * Cq * (A / c) ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hrem).trans ?_)
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : ((n + j + 1 - (n - j) : ℕ) : ℝ) ≤ 3 * j := by
      have : n + j + 1 - (n - j) = 2 * j + 1 := by omega
      rw [this]; push_cast
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      linarith
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hreidx := hole_reindex Ak n j (by omega)
  have hpair : ∑ m ∈ Finset.Icc 1 j, (Ak (n + m) + Ak (n - m)) =
      ∑ m ∈ Finset.Icc 1 j,
        (Real.log (1 + cmbWOf D P c ((n : ℝ) + m) * (1 + θ ((n : ℝ) + m)) / (s ((n : ℝ) + m) - x) ^ 2) +
          Real.log (1 + cmbWOf D P c ((n : ℝ) - m) * (1 + θ ((n : ℝ) - m)) / (s ((n : ℝ) - m) - x) ^ 2)) := by
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm' := Finset.mem_Icc.mp hm
    have e1 := hE3 (n + m) (by omega) (by omega)
    have e2 := hE3 (n - m) (by omega) (by omega)
    have c1 : ((n + m : ℕ) : ℝ) = (n : ℝ) + m := by push_cast; ring
    have c2 : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := by rw [Nat.cast_sub (by omega)]
    rw [c1] at e1
    rw [c2] at e2
    simp only [hAk]
    rw [c1, c2, e1, e2]
    have d1 : (x - s ((n : ℝ) + m)) ^ 2 = (s ((n : ℝ) + m) - x) ^ 2 := by ring
    have d2 : (x - s ((n : ℝ) - m)) ^ 2 = (s ((n : ℝ) - m) - x) ^ 2 := by ring
    rw [d1, d2]
  have hcen : |Ak n - Real.log (1 + cmbWOf D P c n / (s n - x) ^ 2)| ≤ 2 * |θ (n : ℝ)| := by
    have e3 := hE3 n (by omega) (by omega)
    have hd : 0 < (x - s (n : ℝ)) ^ 2 := hxd n (by omega)
    have d1 : (s (n : ℝ) - x) ^ 2 = (x - s (n : ℝ)) ^ 2 := by ring
    have hw0 : 0 ≤ cmbWOf D P c (n : ℝ) := by unfold cmbWOf; positivity
    rw [d1]
    simp only [hAk]
    refine log_ratio_close (δ := |θ (n : ℝ)|) (by positivity) (by positivity) ?_ hθn
    rw [e3]
    have e4 : 1 + cmbWOf D P c (n : ℝ) * (1 + θ (n : ℝ)) / (x - s (n : ℝ)) ^ 2 -
        (1 + cmbWOf D P c (n : ℝ) / (x - s (n : ℝ)) ^ 2) = cmbWOf D P c (n : ℝ) / (x - s (n : ℝ)) ^ 2 * θ (n : ℝ) := by
      field_simp; ring
    rw [e4, abs_mul, abs_of_nonneg (by positivity : 0 ≤ cmbWOf D P c (n : ℝ) / (x - s (n : ℝ)) ^ 2)]
    have : 0 ≤ |θ (n : ℝ)| := abs_nonneg _
    nlinarith only [this]
  -- conversions to `T`
  have hk8 : 1 / ((klow : ℝ) - 1) ≤ 8 / P.ν0 * T := by
    have h0 : 0 < P.ν0 * c / 8 := by positivity
    calc 1 / ((klow : ℝ) - 1) ≤ 1 / (P.ν0 * c / 8) := one_div_le_one_div_of_le h0 hkm1
      _ = 8 / P.ν0 * (1 / c) := by field_simp
      _ ≤ 8 / P.ν0 * T := mul_le_mul_of_nonneg_left h1c (by positivity)
  have hn8 : 1 / (n : ℝ) ≤ 2 / P.ν0 * T := by
    have h0 : 0 < P.ν0 * c / 2 := by positivity
    calc 1 / (n : ℝ) ≤ 1 / (P.ν0 * c / 2) := one_div_le_one_div_of_le h0 hnn
      _ = 2 / P.ν0 * (1 / c) := by field_simp
      _ ≤ 2 / P.ν0 * T := mul_le_mul_of_nonneg_left h1c (by positivity)
  have hjc : (j : ℝ) ≤ c := hjle.trans (div_le_self hc0.le hlogc)
  have hhole : (3 * (j : ℝ)) * (16 * Cq * (A / c) ^ 2) ≤ 48 * Cq * A ^ 2 * T := by
    calc (3 * (j : ℝ)) * (16 * Cq * (A / c) ^ 2) ≤ (3 * c) * (16 * Cq * (A / c) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 48 * Cq * A ^ 2 * (1 / c) := by field_simp; ring
      _ ≤ 48 * Cq * A ^ 2 * T := mul_le_mul_of_nonneg_left h1c (by positivity)
  have hsum1 : (1 / (j : ℝ) + 1 / ((klow : ℝ) - 1)) + (1 / (j : ℝ) + 1 / (n : ℝ)) ≤ (4 + 10 / P.ν0) * T := by
    have : (4 + 10 / P.ν0) * T = 4 * T + 8 / P.ν0 * T + 2 / P.ν0 * T := by ring
    linarith only [this, hjT, hk8, hn8]
  have hLR : |∑ k ∈ Finset.Icc klow (n - j - 1), τ k| + |∑' m : ℕ, τ (n + j + 1 + m)| ≤
      (1 + Cq) * 16 * KO * (4 + 10 / P.ν0) * T := by
    have e : (1 + Cq) * 16 * (KO * ((1 / (j : ℝ) + 1 / ((klow : ℝ) - 1)) + (1 / (j : ℝ) + 1 / (n : ℝ)))) =
        (1 + Cq) * 16 * (KO * (1 / (j : ℝ) + 1 / ((klow : ℝ) - 1))) +
          (1 + Cq) * 16 * (KO * (1 / (j : ℝ) + 1 / (n : ℝ))) := by ring
    have h2 : (1 + Cq) * 16 * (KO * ((1 / (j : ℝ) + 1 / ((klow : ℝ) - 1)) + (1 / (j : ℝ) + 1 / (n : ℝ)))) ≤
        (1 + Cq) * 16 * (KO * ((4 + 10 / P.ν0) * T)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum1 hKO0) hCc
    have e5 : (1 + Cq) * 16 * (KO * ((4 + 10 / P.ν0) * T)) = (1 + Cq) * 16 * KO * (4 + 10 / P.ν0) * T := by ring
    linarith only [hLabs, hRabs, e, h2, e5]
  -- assemble
  have hH : ∑ k ∈ Finset.Icc (n - j) (n + j), τ k =
      Ak n + ∑ m ∈ Finset.Icc 1 j, (Ak (n + m) + Ak (n - m)) +
        ∑ k ∈ Finset.Icc (n - j) (n + j), (τ k - Ak k) := by
    have hd : ∑ k ∈ Finset.Icc (n - j) (n + j), (τ k - Ak k) =
        ∑ k ∈ Finset.Icc (n - j) (n + j), τ k - ∑ k ∈ Finset.Icc (n - j) (n + j), Ak k :=
      Finset.sum_sub_distrib _ _
    rw [hd, hreidx]; ring
  have hHP : holePairOf D P c x n j θ = ∑ m ∈ Finset.Icc 1 j, (Ak (n + m) + Ak (n - m)) +
      Real.log (1 + cmbWOf D P c n / (s n - x) ^ 2) := by
    unfold holePairOf
    rw [hpair]
  have hEq : ∑' k : ℕ, τ (k + 2) - holePairOf D P c x n j θ =
      ∑ k ∈ Finset.Icc 2 (klow - 1), τ k + ∑ k ∈ Finset.Icc klow (n - j - 1), τ k +
        ∑' m : ℕ, τ (n + j + 1 + m) + ∑ k ∈ Finset.Icc (n - j) (n + j), (τ k - Ak k) +
        (Ak n - Real.log (1 + cmbWOf D P c n / (s n - x) ^ 2)) := by
    rw [hsplit, hH, hHP]; ring
  have h2 := abs_le.mp hHrem
  have h3 := abs_le.mp hcen
  show |∑' k : ℕ, τ (k + 2) - holePairOf D P c x n j θ| ≤ Kc * T + 2 * |θ (n : ℝ)| + (1 + Cq) * S
  rw [hEq, abs_le]
  have hKcT : Kc * T = (1 + Cq) * 16 * KO * (4 + 10 / P.ν0) * T + 48 * Cq * A ^ 2 * T := by rw [hKc]; ring
  have l1 := neg_abs_le (∑ k ∈ Finset.Icc klow (n - j - 1), τ k)
  have l2 := le_abs_self (∑ k ∈ Finset.Icc klow (n - j - 1), τ k)
  have r1 := neg_abs_le (∑' m : ℕ, τ (n + j + 1 + m))
  have r2 := le_abs_self (∑' m : ℕ, τ (n + j + 1 + m))
  have s1 := abs_le.mp hsmall
  constructor <;> linarith only [hLR, hhole, hKcT, l1, l2, r1, r2, h2.1, h2.2, h3.1, h3.2, s1.1, s1.2]

theorem width_corr (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ K Kq : ℝ, 0 ≤ K ∧ 0 ≤ Kq ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar < x → ∀ n : ℕ, (Nsplit P.toCutoffParams c : ℝ) ≤ n →
      chiTilde P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTilde P.toCutoffParams c ((n : ℝ) + 1 / 2) →
      ∀ (e : ℕ → ℝ) (θ : ℝ → ℝ) (S : ℝ),
        (∀ k : ℕ, k < Nsplit P.toCutoffParams c / 2 + 1 → |e k| ≤ 1 / 8) →
        ∑ k ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c / 2),
          e k ^ 2 / (x - chiTilde P.toCutoffParams c (k : ℝ)) ^ 2 ≤ S →
        ∑ k ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c / 2),
          e k ^ 2 / (1 + (x - chiTilde P.toCutoffParams c (k : ℝ)) ^ 2) ≤ S →
        (∀ k : ℕ, Nsplit P.toCutoffParams c / 2 + 1 ≤ k → e k ^ 2 ≤ 4 * xj1 P.toCutoffParams c (k : ℝ) ^ 2) →
        (∀ k : ℕ, n - ⌊c / Real.log c⌋₊ ≤ k → k ≤ n + ⌊c / Real.log c⌋₊ →
          e k ^ 2 = cmbW P c (k : ℝ) * (1 + θ (k : ℝ))) →
        |θ (n : ℝ)| ≤ 1 / 2 →
        (∀ k : ℕ, x ≠ chiTilde P.toCutoffParams c ((k + 2 : ℕ) : ℝ)) →
        Summable (fun k : ℕ => e (k + 2) ^ 2 / (1 + (x - chiTilde P.toCutoffParams c ((k + 2 : ℕ) : ℝ)) ^ 2)) ∧
        |∑' k : ℕ, (Real.log (blaschkePairQ (chiTilde P.toCutoffParams c ((k + 2 : ℕ) : ℝ)) (e (k + 2)) x) -
            2 * realLogT x (chiTilde P.toCutoffParams c ((k + 2 : ℕ) : ℝ))) -
          holePair P c x n ⌊c / Real.log c⌋₊ θ| ≤ K * (Real.log c / c) + 2 * |θ (n : ℝ)| + Kq * S := by
  obtain ⟨K, Kq, hK, hKq, h⟩ := width_corrOf OuterStrip.virasoroOuterTipDatum P0 hν
  refine ⟨K, Kq, hK, hKq, fun P hP => ?_⟩
  obtain ⟨c1, hc1, hc⟩ := h P hP
  refine ⟨c1, hc1, fun c hcc x hx n hnN hx1 hx2 e θ S hE0 hS1 hS2 hE1 hE3 hθn hne => ?_⟩
  have hc0 : 0 < c := by linarith
  have hfun := chiTildeOf_virasoro_fun P.toCutoffParams hc0
  have hE3' : ∀ k : ℕ, n - ⌊c / Real.log c⌋₊ ≤ k → k ≤ n + ⌊c / Real.log c⌋₊ →
      e k ^ 2 = cmbWOf OuterStrip.virasoroOuterTipDatum P c (k : ℝ) * (1 + θ (k : ℝ)) := by
    intro k h1 h2; rw [cmbWOf_virasoro P hc0]; exact hE3 k h1 h2
  have h1 := hc c hcc x hx n hnN (by simpa only [hfun] using hx1) (by simpa only [hfun] using hx2) e θ S hE0
    (by simpa only [hfun] using hS1) (by simpa only [hfun] using hS2) hE1 hE3' hθn (by simpa only [hfun] using hne)
  rw [hfun, holePairOf_virasoro P hc0] at h1
  exact h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.width_corr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms width_corr

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
