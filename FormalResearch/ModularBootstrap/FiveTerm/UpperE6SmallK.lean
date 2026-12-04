module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6FloorComb
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Low
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Xsplit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Amp

/-!
# FIVE-U package E6, step 5c(ii): the small-`k` block of the width series

For `k ≤ N_split/2` the true heights satisfy `ε'_k² ≤ C λ³` (E1: `η_k² ≤ C λ k^{2/3}`, and `k xj1(k) ≤ K λ k^{2/3}`
from `chiSh_sizes`), and `x - χ̃_k ≥ r_g > 0` for `x ≥ x_split` (`growth_of_lower`).  Hence the two weighted sums
over `[2, N/2]` are `≤ C/c`.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open UpperDesign UpperE1 OuterStrip

/-- The gap `χ̃_N - χ̃_a ≥ r_g` for `1 ≤ a ≤ N/2`. -/
theorem small_gapOf (D : OuterStrip.OuterTipDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ rg : ℝ, 0 < rg ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a → 2 * a ≤ (Nsplit P0 c : ℝ) →
      rg ≤ chiTildeOf D P0 c (Nsplit P0 c : ℝ) - chiTildeOf D P0 c a := by
  obtain ⟨C0, c1s, hc1s, hsc⟩ := chiTildeOf_scaleHyp D P0 hν
  obtain ⟨b, amin, c1l, hb, ha, hc1l, hlow⟩ := lowerHyp_chiTildeOf D P0 hν
  obtain ⟨c1m, hc1m, hm⟩ := UpperE8.chiTildeOf_mono D P0 hν
  obtain ⟨rx, hrx, c1x, hc1x, hxs⟩ := xsplit_geOf D P0 hν
  have hν0 := P0.ν0_pos
  have hq : 1 < (2 : ℝ) ^ b := Real.one_lt_rpow (by norm_num) hb
  refine ⟨rx * (1 - ((2 : ℝ) ^ b)⁻¹), mul_pos hrx (by
    have : ((2 : ℝ) ^ b)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
    linarith), max (max (max c1s c1l) (max c1m c1x)) (max (2 / P0.ν0) (4 * amin / P0.ν0)),
    le_trans hc1s (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), ?_⟩
  intro c hc a ha1 hNa
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcs, hcl⟩, hcm, hcx⟩, hc2, hca⟩ := hc
  have hNge := nsplit_ge P0 hc2
  set N : ℝ := (Nsplit P0 c : ℝ) with hN
  have hνc : 4 * amin ≤ P0.ν0 * c := by have := (div_le_iff₀ hν0).mp hca; linarith
  set a' : ℝ := max a amin with ha'
  have haa' : a ≤ a' := le_max_left _ _
  have hamin : amin ≤ a' := le_max_right _ _
  have ha'N : 2 * a' ≤ N := by
    rcases le_total a amin with h | h
    · rw [ha', max_eq_right h]; linarith only [hNge.2, hνc]
    · rw [ha', max_eq_left h]; exact hNa
  have ha'1 : 1 ≤ a' := ha1.trans haa'
  obtain ⟨hmono, hpos⟩ := hm c hcm
  have hgrow := growth_of_lower (hsc c hcs) (hlow c hcl) ha hamin (show a' ≤ N by linarith)
  have ha'0 : 0 < a' := by linarith
  have hr2 : 2 ≤ N / a' := by rw [le_div_iff₀ ha'0]; linarith
  have hpow : (2 : ℝ) ^ b ≤ (N / a') ^ b := Real.rpow_le_rpow (by norm_num) hr2 hb.le
  have hu' : 0 ≤ chiTildeOf D P0 c a' - xiStar := (sub_pos.mpr (hpos a' ha'1)).le
  have h3 : (2 : ℝ) ^ b * (chiTildeOf D P0 c a' - xiStar) ≤ chiTildeOf D P0 c N - xiStar :=
    (mul_le_mul_of_nonneg_right hpow hu').trans hgrow
  have hq0 : 0 < (2 : ℝ) ^ b := by positivity
  have h4 : chiTildeOf D P0 c a' - xiStar ≤ ((2 : ℝ) ^ b)⁻¹ * (chiTildeOf D P0 c N - xiStar) := by
    rw [inv_mul_eq_div, le_div_iff₀ hq0]; linarith
  have hxN : xiStar + rx ≤ chiTildeOf D P0 c N := hxs c hcx
  have h5 : chiTildeOf D P0 c a ≤ chiTildeOf D P0 c a' := hmono (mem_Ici.2 ha1) (mem_Ici.2 ha'1) haa'
  have hqi : 0 ≤ ((2 : ℝ) ^ b)⁻¹ := by positivity
  have hqi1 : ((2 : ℝ) ^ b)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  nlinarith only [h4, h5, hxN, hqi, hqi1, mul_le_mul_of_nonneg_left hxN hqi]

theorem small_gap (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ rg : ℝ, 0 < rg ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a → 2 * a ≤ (Nsplit P0 c : ℝ) →
      rg ≤ chiTilde P0 c (Nsplit P0 c : ℝ) - chiTilde P0 c a := by
  obtain ⟨rg, hrg, c1, hc1, h⟩ := small_gapOf OuterStrip.virasoroOuterTipDatum P0 hν
  refine ⟨rg, hrg, c1, hc1, fun c hc a ha1 hNa => ?_⟩
  have hfun := chiTildeOf_virasoro_fun P0 (show 0 < c by linarith)
  simpa only [hfun] using h c hc a ha1 hNa

lemma lam_cube {c : ℝ} (hc : 0 < c) : (kTip * c) ^ 2 * lam c ^ 3 = 1 := by
  have h := epsA_cube hc (show (0 : ℝ) < 1 by norm_num)
  have e : epsA c 1 = lam c := by unfold epsA; simp
  rw [e] at h
  simpa using h

lemma rpow23_cube {k : ℝ} (hk : 0 ≤ k) : (k ^ (2 / 3 : ℝ)) ^ 3 = k ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hk, ← Real.rpow_natCast]
  norm_num

/-- **The small-`k` block**: for `2 ≤ k ≤ N/2` the heights satisfy `ε'_k² ≤ C λ³`, `x - χ̃_k ≥ r_g`, and
the two weighted sums over `[2, N/2]` are `≤ (1 + C_e) K_s / c`. -/
theorem small_sumOf (D : OuterStrip.UpperDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ Ks rg : ℝ, 0 ≤ Ks ∧ 0 < rg ∧
    ∀ Ce : ℝ, 0 ≤ Ce → ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P0 c → etaOf D P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → etaOf D P c k ^ 2 ≤ lam c) →
      ∀ x : ℝ, xsplitOf D.toOuterTipDatum P0 c ≤ x →
        (∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P0 c / 2 → rg ≤ x - chiTildeOf D.toOuterTipDatum P0 c (k : ℝ)) ∧
        ∑ k ∈ Finset.Icc 2 (Nsplit P0 c / 2), epsPrimeOf D P c k ^ 2 / (x - chiTildeOf D.toOuterTipDatum P0 c (k : ℝ)) ^ 2 ≤
          (1 + Ce) * Ks / c ∧
        ∑ k ∈ Finset.Icc 2 (Nsplit P0 c / 2), epsPrimeOf D P c k ^ 2 / (1 + (x - chiTildeOf D.toOuterTipDatum P0 c (k : ℝ)) ^ 2) ≤
          (1 + Ce) * Ks / c := by
  obtain ⟨K, hK1, c1x, hc1x, hsz⟩ := chiShOf_sizes D.toOuterStripDatum P0
  obtain ⟨rg, hrg, c1g, hc1g, hgap⟩ := small_gapOf D.toOuterTipDatum P0 hν
  have hk := kTip_pos
  have hν0 := P0.ν0_pos
  set Ks : ℝ := P0.ν0 * K ^ 2 * (1 + rg⁻¹ ^ 2) / kTip ^ 2 with hKs
  have hKs0 : 0 ≤ Ks := by positivity
  refine ⟨Ks, rg, hKs0, hrg, fun Ce hCe P hP => ?_⟩
  subst hP
  refine ⟨max (max c1x c1g) (2 / P.ν0), le_trans hc1x (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro c hc hη1 hη2 x hx
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcx, hcg⟩, hc2⟩ := hc
  set P0 := P.toCutoffParams with hP0
  have hc1 : 1 ≤ c := le_trans hc1x (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (by
    simp only [max_le_iff]; exact ⟨⟨hcx, hcg⟩, hc2⟩)))
  have hc0 : 0 < c := by linarith
  have hNge := nsplit_ge P0 hc2
  set N : ℕ := Nsplit P0 c with hN
  have hN2 : (N : ℝ) ≤ P0.ν0 * c := Nat.floor_le (by positivity)
  have hhalf : ∀ k : ℕ, k ≤ N / 2 → 2 * (k : ℝ) ≤ N := fun k hk => by
    have : 2 * k ≤ N := by omega
    exact_mod_cast this
  have hgapx : ∀ k : ℕ, 2 ≤ k → k ≤ N / 2 → rg ≤ x - chiTildeOf D.toOuterTipDatum P0 c (k : ℝ) := by
    intro k hk2 hkN
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have := hgap c hcg (k : ℝ) h1 (hhalf k hkN)
    have hx' : chiTildeOf D.toOuterTipDatum P0 c (N : ℝ) ≤ x := hx
    linarith
  have hlam0 : 0 ≤ lam c := by
    have := epsA_pos hc0 (show (0 : ℝ) < 1 by norm_num)
    unfold epsA at this; simpa using this.le
  have hcube := lam_cube hc0
  -- pointwise bound
  have hpt : ∀ k : ℕ, 2 ≤ k → k ≤ N / 2 → epsPrimeOf D P c k ^ 2 ≤ (1 + Ce) * K ^ 2 * lam c ^ 3 := by
    intro k hk2 hkN
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hk0 : (0 : ℝ) < k := by linarith
    have hkc : (k : ℝ) ≤ kTip / 4 * c := by
      have h1 := hhalf k hkN
      have h2 : P0.ν0 * c ≤ kTip / 10 * c := mul_le_mul_of_nonneg_right hν hc0.le
      nlinarith only [h1, h2, hN2, hk, hc0]
    obtain ⟨-, -, -, -, -, hxj0, -, hxj, -, -⟩ := hsz c hcx (k : ℝ) hk1 hkc
    set u : ℝ := (k : ℝ) ^ (2 / 3 : ℝ) with hu
    have hu1 : 1 ≤ u := Real.one_le_rpow hk1 (by norm_num)
    have hu0 : 0 ≤ u := by linarith
    have hu3 : u ^ 3 = (k : ℝ) ^ 2 := rpow23_cube hk0.le
    have hη : etaOf D P c k ^ 2 ≤ (1 + Ce) * lam c * u := by
      by_cases hkn : k ≤ P.n0
      · have := hη2 k hk2 hkn
        nlinarith only [this, hu1, hlam0, hCe, mul_nonneg hlam0 (sub_nonneg.mpr hu1), mul_nonneg hCe (mul_nonneg hlam0 hu0)]
      · have := hη1 k (by omega) (by omega)
        nlinarith only [this, hu1, hlam0, hCe, mul_nonneg hlam0 (sub_nonneg.mpr hu1), mul_nonneg hCe (mul_nonneg hlam0 hu0)]
    have hxj' : (k : ℝ) * xj1Of D.toOuterStripDatum P0 c (k : ℝ) ≤ K * (lam c * u) := by
      have := hxj
      unfold epsA at this
      rw [mul_comm] at this
      simpa [hu, mul_comm, mul_assoc, mul_left_comm] using this
    have hxk0 : 0 ≤ (k : ℝ) * xj1Of D.toOuterStripDatum P0 c (k : ℝ) := by positivity
    have hsq : ((k : ℝ) * xj1Of D.toOuterStripDatum P0 c (k : ℝ)) ^ 2 ≤ (K * (lam c * u)) ^ 2 := pow_le_pow_left₀ hxk0 hxj' 2
    have hkey : epsPrimeOf D P c k ^ 2 * (k : ℝ) ^ 2 ≤ (1 + Ce) * K ^ 2 * lam c ^ 3 * (k : ℝ) ^ 2 := by
      rw [epsPrimeOf_eq D, mul_pow, mul_assoc, mul_comm (xj1Of D.toOuterStripDatum P0 c (k : ℝ) ^ 2), ← mul_pow]
      calc etaOf D P c k ^ 2 * ((k : ℝ) * xj1Of D.toOuterStripDatum P0 c (k : ℝ)) ^ 2 ≤ ((1 + Ce) * lam c * u) * (K * (lam c * u)) ^ 2 :=
            mul_le_mul hη hsq (by positivity) (by positivity)
        _ = (1 + Ce) * K ^ 2 * lam c ^ 3 * u ^ 3 := by ring
        _ = _ := by rw [hu3]
    exact le_of_mul_le_mul_right hkey (by positivity)
  have hW0 : 0 ≤ 1 + rg⁻¹ ^ 2 := by positivity
  have hB0 : 0 ≤ (1 + Ce) * K ^ 2 * lam c ^ 3 := by positivity
  have hcard : ((Finset.Icc 2 (N / 2)).card : ℝ) ≤ P0.ν0 * c := by
    rw [Nat.card_Icc]
    have : (N / 2 + 1 - 2 : ℕ) ≤ N := by omega
    exact (by exact_mod_cast this : ((N / 2 + 1 - 2 : ℕ) : ℝ) ≤ N).trans hN2
  have hfin : P0.ν0 * c * ((1 + Ce) * K ^ 2 * lam c ^ 3 * (1 + rg⁻¹ ^ 2)) = (1 + Ce) * Ks / c := by
    have hl3 : lam c ^ 3 = 1 / (kTip * c) ^ 2 := by
      rw [eq_div_iff (by positivity)]; linarith only [hcube, mul_comm ((kTip * c) ^ 2) (lam c ^ 3)]
    rw [hl3, hKs]; field_simp
  refine ⟨hgapx, ?_, ?_⟩
  · have hb : ∀ k ∈ Finset.Icc 2 (N / 2), epsPrimeOf D P c k ^ 2 / (x - chiTildeOf D.toOuterTipDatum P0 c (k : ℝ)) ^ 2 ≤
        (1 + Ce) * K ^ 2 * lam c ^ 3 * (1 + rg⁻¹ ^ 2) := by
      intro k hk
      obtain ⟨hk2, hkN⟩ := Finset.mem_Icc.mp hk
      have hd := hgapx k hk2 hkN
      have hd2 : rg ^ 2 ≤ (x - chiTildeOf D.toOuterTipDatum P0 c (k : ℝ)) ^ 2 := pow_le_pow_left₀ hrg.le hd 2
      have h1 : epsPrimeOf D P c k ^ 2 / (x - chiTildeOf D.toOuterTipDatum P0 c (k : ℝ)) ^ 2 ≤ epsPrimeOf D P c k ^ 2 / rg ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hd2
      have h2 := hpt k hk2 hkN
      calc _ ≤ epsPrimeOf D P c k ^ 2 / rg ^ 2 := h1
        _ = epsPrimeOf D P c k ^ 2 * rg⁻¹ ^ 2 := by rw [div_eq_mul_inv, inv_pow]
        _ ≤ (1 + Ce) * K ^ 2 * lam c ^ 3 * (rg⁻¹ ^ 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ ≤ _ := by nlinarith only [hB0]
    refine (Finset.sum_le_sum hb).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← hfin]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  · have hb : ∀ k ∈ Finset.Icc 2 (N / 2), epsPrimeOf D P c k ^ 2 / (1 + (x - chiTildeOf D.toOuterTipDatum P0 c (k : ℝ)) ^ 2) ≤
        (1 + Ce) * K ^ 2 * lam c ^ 3 * (1 + rg⁻¹ ^ 2) := by
      intro k hk
      obtain ⟨hk2, hkN⟩ := Finset.mem_Icc.mp hk
      have h1 : epsPrimeOf D P c k ^ 2 / (1 + (x - chiTildeOf D.toOuterTipDatum P0 c (k : ℝ)) ^ 2) ≤ epsPrimeOf D P c k ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [sq_nonneg (epsPrimeOf D P c k), mul_nonneg (sq_nonneg (epsPrimeOf D P c k)) (sq_nonneg (x - chiTildeOf D.toOuterTipDatum P0 c (k : ℝ)))]
      have h2 := hpt k hk2 hkN
      refine h1.trans (h2.trans ?_)
      nlinarith only [hB0, sq_nonneg rg⁻¹]
    refine (Finset.sum_le_sum hb).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← hfin]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- **The small-`k` block**: for `2 ≤ k ≤ N/2` the heights satisfy `ε'_k² ≤ C λ³`, `x - χ̃_k ≥ r_g`, and
the two weighted sums over `[2, N/2]` are `≤ (1 + C_e) K_s / c`. -/
theorem small_sum (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ Ks rg : ℝ, 0 ≤ Ks ∧ 0 < rg ∧
    ∀ Ce : ℝ, 0 ≤ Ce → ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P0 c → eta P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → eta P c k ^ 2 ≤ lam c) →
      ∀ x : ℝ, xsplit P0 c ≤ x →
        (∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P0 c / 2 → rg ≤ x - chiTilde P0 c (k : ℝ)) ∧
        ∑ k ∈ Finset.Icc 2 (Nsplit P0 c / 2), epsPrime P c k ^ 2 / (x - chiTilde P0 c (k : ℝ)) ^ 2 ≤
          (1 + Ce) * Ks / c ∧
        ∑ k ∈ Finset.Icc 2 (Nsplit P0 c / 2), epsPrime P c k ^ 2 / (1 + (x - chiTilde P0 c (k : ℝ)) ^ 2) ≤
          (1 + Ce) * Ks / c := by
  obtain ⟨K, hK1, c1x, hc1x, hsz⟩ := chiSh_sizes P0
  obtain ⟨rg, hrg, c1g, hc1g, hgap⟩ := small_gap P0 hν
  have hk := kTip_pos
  have hν0 := P0.ν0_pos
  set Ks : ℝ := P0.ν0 * K ^ 2 * (1 + rg⁻¹ ^ 2) / kTip ^ 2 with hKs
  have hKs0 : 0 ≤ Ks := by positivity
  refine ⟨Ks, rg, hKs0, hrg, fun Ce hCe P hP => ?_⟩
  subst hP
  refine ⟨max (max c1x c1g) (2 / P.ν0), le_trans hc1x (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro c hc hη1 hη2 x hx
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcx, hcg⟩, hc2⟩ := hc
  set P0 := P.toCutoffParams with hP0
  have hc1 : 1 ≤ c := le_trans hc1x (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (by
    simp only [max_le_iff]; exact ⟨⟨hcx, hcg⟩, hc2⟩)))
  have hc0 : 0 < c := by linarith
  have hNge := nsplit_ge P0 hc2
  set N : ℕ := Nsplit P0 c with hN
  have hN2 : (N : ℝ) ≤ P0.ν0 * c := Nat.floor_le (by positivity)
  have hhalf : ∀ k : ℕ, k ≤ N / 2 → 2 * (k : ℝ) ≤ N := fun k hk => by
    have : 2 * k ≤ N := by omega
    exact_mod_cast this
  have hgapx : ∀ k : ℕ, 2 ≤ k → k ≤ N / 2 → rg ≤ x - chiTilde P0 c (k : ℝ) := by
    intro k hk2 hkN
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have := hgap c hcg (k : ℝ) h1 (hhalf k hkN)
    have hx' : chiTilde P0 c (N : ℝ) ≤ x := hx
    linarith
  have hlam0 : 0 ≤ lam c := by
    have := epsA_pos hc0 (show (0 : ℝ) < 1 by norm_num)
    unfold epsA at this; simpa using this.le
  have hcube := lam_cube hc0
  -- pointwise bound
  have hpt : ∀ k : ℕ, 2 ≤ k → k ≤ N / 2 → epsPrime P c k ^ 2 ≤ (1 + Ce) * K ^ 2 * lam c ^ 3 := by
    intro k hk2 hkN
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hk0 : (0 : ℝ) < k := by linarith
    have hkc : (k : ℝ) ≤ kTip / 4 * c := by
      have h1 := hhalf k hkN
      have h2 : P0.ν0 * c ≤ kTip / 10 * c := mul_le_mul_of_nonneg_right hν hc0.le
      nlinarith only [h1, h2, hN2, hk, hc0]
    obtain ⟨-, -, -, -, -, hxj0, -, hxj, -, -⟩ := hsz c hcx (k : ℝ) hk1 hkc
    set u : ℝ := (k : ℝ) ^ (2 / 3 : ℝ) with hu
    have hu1 : 1 ≤ u := Real.one_le_rpow hk1 (by norm_num)
    have hu0 : 0 ≤ u := by linarith
    have hu3 : u ^ 3 = (k : ℝ) ^ 2 := rpow23_cube hk0.le
    have hη : eta P c k ^ 2 ≤ (1 + Ce) * lam c * u := by
      by_cases hkn : k ≤ P.n0
      · have := hη2 k hk2 hkn
        nlinarith only [this, hu1, hlam0, hCe, mul_nonneg hlam0 (sub_nonneg.mpr hu1), mul_nonneg hCe (mul_nonneg hlam0 hu0)]
      · have := hη1 k (by omega) (by omega)
        nlinarith only [this, hu1, hlam0, hCe, mul_nonneg hlam0 (sub_nonneg.mpr hu1), mul_nonneg hCe (mul_nonneg hlam0 hu0)]
    have hxj' : (k : ℝ) * xj1 P0 c (k : ℝ) ≤ K * (lam c * u) := by
      have := hxj
      unfold epsA at this
      rw [mul_comm] at this
      simpa [hu, mul_comm, mul_assoc, mul_left_comm] using this
    have hxk0 : 0 ≤ (k : ℝ) * xj1 P0 c (k : ℝ) := by positivity
    have hsq : ((k : ℝ) * xj1 P0 c (k : ℝ)) ^ 2 ≤ (K * (lam c * u)) ^ 2 := pow_le_pow_left₀ hxk0 hxj' 2
    have hkey : epsPrime P c k ^ 2 * (k : ℝ) ^ 2 ≤ (1 + Ce) * K ^ 2 * lam c ^ 3 * (k : ℝ) ^ 2 := by
      rw [epsPrime_eq, mul_pow, mul_assoc, mul_comm (xj1 P0 c (k : ℝ) ^ 2), ← mul_pow]
      calc eta P c k ^ 2 * ((k : ℝ) * xj1 P0 c (k : ℝ)) ^ 2 ≤ ((1 + Ce) * lam c * u) * (K * (lam c * u)) ^ 2 :=
            mul_le_mul hη hsq (by positivity) (by positivity)
        _ = (1 + Ce) * K ^ 2 * lam c ^ 3 * u ^ 3 := by ring
        _ = _ := by rw [hu3]
    exact le_of_mul_le_mul_right hkey (by positivity)
  have hW0 : 0 ≤ 1 + rg⁻¹ ^ 2 := by positivity
  have hB0 : 0 ≤ (1 + Ce) * K ^ 2 * lam c ^ 3 := by positivity
  have hcard : ((Finset.Icc 2 (N / 2)).card : ℝ) ≤ P0.ν0 * c := by
    rw [Nat.card_Icc]
    have : (N / 2 + 1 - 2 : ℕ) ≤ N := by omega
    exact (by exact_mod_cast this : ((N / 2 + 1 - 2 : ℕ) : ℝ) ≤ N).trans hN2
  have hfin : P0.ν0 * c * ((1 + Ce) * K ^ 2 * lam c ^ 3 * (1 + rg⁻¹ ^ 2)) = (1 + Ce) * Ks / c := by
    have hl3 : lam c ^ 3 = 1 / (kTip * c) ^ 2 := by
      rw [eq_div_iff (by positivity)]; linarith only [hcube, mul_comm ((kTip * c) ^ 2) (lam c ^ 3)]
    rw [hl3, hKs]; field_simp
  refine ⟨hgapx, ?_, ?_⟩
  · have hb : ∀ k ∈ Finset.Icc 2 (N / 2), epsPrime P c k ^ 2 / (x - chiTilde P0 c (k : ℝ)) ^ 2 ≤
        (1 + Ce) * K ^ 2 * lam c ^ 3 * (1 + rg⁻¹ ^ 2) := by
      intro k hk
      obtain ⟨hk2, hkN⟩ := Finset.mem_Icc.mp hk
      have hd := hgapx k hk2 hkN
      have hd2 : rg ^ 2 ≤ (x - chiTilde P0 c (k : ℝ)) ^ 2 := pow_le_pow_left₀ hrg.le hd 2
      have h1 : epsPrime P c k ^ 2 / (x - chiTilde P0 c (k : ℝ)) ^ 2 ≤ epsPrime P c k ^ 2 / rg ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hd2
      have h2 := hpt k hk2 hkN
      calc _ ≤ epsPrime P c k ^ 2 / rg ^ 2 := h1
        _ = epsPrime P c k ^ 2 * rg⁻¹ ^ 2 := by rw [div_eq_mul_inv, inv_pow]
        _ ≤ (1 + Ce) * K ^ 2 * lam c ^ 3 * (rg⁻¹ ^ 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ ≤ _ := by nlinarith only [hB0]
    refine (Finset.sum_le_sum hb).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← hfin]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  · have hb : ∀ k ∈ Finset.Icc 2 (N / 2), epsPrime P c k ^ 2 / (1 + (x - chiTilde P0 c (k : ℝ)) ^ 2) ≤
        (1 + Ce) * K ^ 2 * lam c ^ 3 * (1 + rg⁻¹ ^ 2) := by
      intro k hk
      obtain ⟨hk2, hkN⟩ := Finset.mem_Icc.mp hk
      have h1 : epsPrime P c k ^ 2 / (1 + (x - chiTilde P0 c (k : ℝ)) ^ 2) ≤ epsPrime P c k ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [sq_nonneg (epsPrime P c k), mul_nonneg (sq_nonneg (epsPrime P c k)) (sq_nonneg (x - chiTilde P0 c (k : ℝ)))]
      have h2 := hpt k hk2 hkN
      refine h1.trans (h2.trans ?_)
      nlinarith only [hB0, sq_nonneg rg⁻¹]
    refine (Finset.sum_le_sum hb).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← hfin]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.small_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms small_gap

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.small_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms small_sum

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
