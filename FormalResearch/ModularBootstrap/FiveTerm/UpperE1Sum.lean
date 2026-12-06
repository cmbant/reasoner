module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Xsplit

/-!
# FIVE-U package E1, the site-shift sum `|χ'_1 - χ^sh_1| + ∑_{k=2}^{2N} |χ̃_k - χ^sh_k| ≤ Cλ` (Lemma C11 (1), last sentence)

`τ̂^{-1}` is 2-Lipschitz on `[3λ/4, 1/2]` (`tauHatInv_lip`); with `θ = 1` at `a = 1` this gives
`|χ'_1(d) - χ̃_1| ≤ 2λ|d|/κ_comb` (`chi1_close`), and `χ̃_1` is within `Cλ` of `χ^sh_1` by `taper_zeroth`.  The sum over `2 ≤ k ≤ 2N`
of the `j = 0` taper bound is `Cλ(∑ k^{-4/3} + c^{-2/3} ∑_{k ≤ 2N} k^{-2/3}) ≤ Cλ(S + 3·2^{4/3})` since
`∑_{k ≤ n} k^{-2/3} ≤ 3 n^{1/3}` (Bernoulli).  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

/-- `n^{1/3} ≤ (n+1)^{1/3} - (1/3)(n+1)^{-2/3}` (concavity of the cube root). -/
lemma rpow_third_step (n : ℕ) :
    ((n : ℝ) + 1) ^ (-(2 / 3) : ℝ) ≤ 3 * (((n : ℝ) + 1) ^ (1 / 3 : ℝ) - (n : ℝ) ^ (1 / 3 : ℝ)) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hb := _root_.rpow_one_add_le_one_add_mul_self (s := -(1 / ((n : ℝ) + 1))) (p := 1 / 3)
    (by rw [neg_le_neg_iff]; exact (div_le_one hn1).mpr (by linarith)) (by norm_num) (by norm_num)
  have e1 : (1 : ℝ) + -(1 / ((n : ℝ) + 1)) = (n : ℝ) / ((n : ℝ) + 1) := by field_simp; ring
  rw [e1, Real.div_rpow hn0 hn1.le] at hb
  have e2 : ((n : ℝ) + 1) ^ (-(2 / 3) : ℝ) = ((n : ℝ) + 1) ^ (1 / 3 : ℝ) / ((n : ℝ) + 1) := by
    rw [show (-(2 / 3) : ℝ) = 1 / 3 - 1 by norm_num, Real.rpow_sub hn1, Real.rpow_one]
  have hq : 0 < ((n : ℝ) + 1) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn1 _
  rw [div_le_iff₀ hq] at hb
  rw [e2, div_le_iff₀ hn1]
  have h3 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ ((n : ℝ) + 1) ^ (1 / 3 : ℝ) * (1 + 1 / 3 * -(1 / ((n : ℝ) + 1))) := by
    rw [mul_comm]; exact hb
  have e3 : ((n : ℝ) + 1) ^ (1 / 3 : ℝ) * (1 + 1 / 3 * -(1 / ((n : ℝ) + 1))) =
      ((n : ℝ) + 1) ^ (1 / 3 : ℝ) - ((n : ℝ) + 1) ^ (1 / 3 : ℝ) / (3 * ((n : ℝ) + 1)) := by
    field_simp; ring
  rw [e3] at h3
  have e4 : ((n : ℝ) + 1) ^ (1 / 3 : ℝ) / (3 * ((n : ℝ) + 1)) * (3 * ((n : ℝ) + 1)) = ((n : ℝ) + 1) ^ (1 / 3 : ℝ) := by
    field_simp
  nlinarith only [h3, e4, hn1, hq]

lemma sum_rpow_neg_two_thirds_le (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ((k : ℕ) : ℝ) ^ (-(2 / 3) : ℝ) ≤ 3 * (n : ℝ) ^ (1 / 3 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have := rpow_third_step n
    push_cast
    linarith only [ih, this]

/-- `τ̂^{-1}` is `2`-Lipschitz on the levels `[3λ/4, 1/2]`, over `D : OuterTipDatum`. -/
theorem tauHatInvOf_lip (D : OuterTipDatum) (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ s s' : ℝ,
    3 / 4 * lam c ≤ s → s ≤ 1 / 2 → 3 / 4 * lam c ≤ s' → s' ≤ 1 / 2 →
    |tauHatInvOf D P c s - tauHatInvOf D P c s'| ≤ 2 * |s - s'| := by
  obtain ⟨c1t, hc1t, htinv⟩ := tauHatInvOf_spec D P
  obtain ⟨Kw, c1w, hKw, hc1w, hlip⟩ := tauHatOf_lip_below D P
  have hC1 := c1K0_pos
  obtain ⟨cL, hcL, hL⟩ := lam_mul_large (4 * (1 + c1K0) * Kw)
  refine ⟨max (max c1t c1w) cL, le_trans hc1t (le_trans (le_max_left _ _) (le_max_left _ _)), fun c hc s s' h1 h2 h3 h4 => ?_⟩
  have hct : c1t ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcw : c1w ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcL' : cL ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  obtain ⟨a1, a2, a3⟩ := htinv c hct s h1 h2
  obtain ⟨b1, b2, b3⟩ := htinv c hct s' h3 h4
  have hKc : Kw / c ≤ lam c / (4 * (1 + c1K0)) := by
    rw [div_le_div_iff₀ hc0 (by positivity)]; linarith only [hL c hcL']
  have key : ∀ (u v : ℝ), xiStar + Kw / c ≤ u → u ≤ v → v ≤ xiStar + 1 →
      |u - v| ≤ 2 * |tauHatOf D P c u - tauHatOf D P c v| := by
    intro u v hu huv hv
    have := hlip c hcw u v hu huv hv
    rw [abs_of_nonpos (by linarith : u - v ≤ 0), abs_of_nonpos (by
      have := hlip c hcw u v hu huv hv; linarith : tauHatOf D P c u - tauHatOf D P c v ≤ 0)]
    linarith
  rcases le_total (tauHatInvOf D P c s) (tauHatInvOf D P c s') with h | h
  · have := key _ _ (by linarith) h b2
    rwa [a3, b3] at this
  · have := key _ _ (by linarith) h a2
    rw [abs_sub_comm, abs_sub_comm s]
    rwa [a3, b3] at this

/-- `τ̂^{-1}` is `2`-Lipschitz on the levels `[3λ/4, 1/2]` (Virasoro instance of `tauHatInvOf_lip`). -/
theorem tauHatInv_lip (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ s s' : ℝ,
    3 / 4 * lam c ≤ s → s ≤ 1 / 2 → 3 / 4 * lam c ≤ s' → s' ≤ 1 / 2 →
    |tauHatInv P c s - tauHatInv P c s'| ≤ 2 * |s - s'| := by
  obtain ⟨c1, hc1, h⟩ := tauHatInvOf_lip virasoroOuterTipDatum P
  refine ⟨c1, hc1, fun c hc s s' h1 h2 h3 h4 => ?_⟩
  have := h c hc s s' h1 h2 h3 h4
  rwa [tauHatInvOf_virasoro, tauHatInvOf_virasoro] at this

lemma thetaCut_one_of_le {t : ℝ} (ht : t ≤ 1) : thetaCut t = 1 := by
  unfold thetaCut
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

/-- `|χ'_1(d) - χ̃_1| ≤ λ` for `|d| ≤ 1/100`. -/
theorem chi1Of_close (D : OuterTipDatum) (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 →
    1 ≤ Nsplit P c → |chi1Of D P c d - chiTildeOf D P c 1| ≤ lam c := by
  obtain ⟨c1l, hc1l, hl⟩ := tauHatInvOf_lip D P
  have hk := kTip_pos
  refine ⟨max c1l (3 / kTip + 1), le_trans hc1l (le_max_left _ _), fun c hc d hd hN => ?_⟩
  have hcl : c1l ≤ c := (le_max_left _ _).trans hc
  have hc3 : 3 / kTip + 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by
    have : 0 < 3 / kTip := by positivity
    linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  have hlam1 : lam c ≤ 1 / 2 := by
    have h3 : 3 ≤ kTip * c := by
      have : 3 / kTip ≤ c := by linarith
      rw [div_le_iff₀ hk] at this; linarith
    have h4 : lam c ^ 3 ≤ (1 / 2) ^ 3 := by
      rw [show lam c = lambdaComb c from rfl, lambdaComb_cube hc0]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact (pow_le_pow_iff_left₀ hlam0.le (by norm_num) (by norm_num)).mp h4
  obtain ⟨ha1, ha2⟩ := airyZero_one
  obtain ⟨hκ1, hκ2⟩ := kappaComb_bounds
  have habs : |airyZero 1| = -airyZero 1 := abs_of_neg (by linarith)
  have hd2 := abs_le.mp hd
  have hlev1 : 3 / 4 ≤ (|airyZero 1| + d) / kappaComb := by
    rw [le_div_iff₀ kappaComb_pos, habs]; nlinarith
  have hlev2 : (|airyZero 1| + d) / kappaComb ≤ 1 := by
    rw [div_le_iff₀ kappaComb_pos, habs]; nlinarith
  have hl1 : 3 / 4 ≤ |airyZero 1| / kappaComb := by
    rw [le_div_iff₀ kappaComb_pos, habs]; nlinarith
  have hl2 : |airyZero 1| / kappaComb ≤ 1 := by
    rw [div_le_iff₀ kappaComb_pos, habs]; nlinarith
  have hs1 : 3 / 4 * lam c ≤ lam c * (|airyZero 1| + d) / kappaComb := by
    rw [mul_div_assoc]; nlinarith
  have hs2 : lam c * (|airyZero 1| + d) / kappaComb ≤ 1 / 2 := by
    rw [mul_div_assoc]; nlinarith
  have hs1' : 3 / 4 * lam c ≤ lam c * (|airyZero 1| / kappaComb) := by nlinarith
  have hs2' : lam c * (|airyZero 1| / kappaComb) ≤ 1 / 2 := by nlinarith
  have hct : chiTildeOf D P c 1 = tauHatInvOf D P c (lam c * (|airyZero 1| / kappaComb)) := by
    unfold chiTildeOf
    have hN1 : (1 : ℝ) ≤ 2 * (Nsplit P c : ℝ) := by
      have : (1 : ℝ) ≤ (Nsplit P c : ℝ) := by exact_mod_cast hN
      linarith
    rw [ite_eq_left hN1]  -- deprecated alias is fine
    have hθ : thetaCut (1 / (Nsplit P c : ℝ)) = 1 := by
      apply thetaCut_one_of_le
      have : (1 : ℝ) ≤ (Nsplit P c : ℝ) := by exact_mod_cast hN
      rw [div_le_one (by linarith)]; exact this
    rw [hθ]
    have : airySite 1 = |airyZero 1| / kappaComb := by
      have := airySite_nodes (k := 1) le_rfl
      simpa using this
    rw [this]; ring_nf
  have hchi : chi1Of D P c d = tauHatInvOf D P c (lam c * (|airyZero 1| + d) / kappaComb) := rfl
  rw [hct, hchi]
  have := hl c hcl _ _ hs1 hs2 hs1' hs2'
  refine this.trans ?_
  have e : lam c * (|airyZero 1| + d) / kappaComb - lam c * (|airyZero 1| / kappaComb) = lam c * d / kappaComb := by
    field_simp; ring
  rw [e, abs_div, abs_mul, abs_of_pos hlam0, abs_of_pos kappaComb_pos]
  rw [mul_div_assoc]
  have : lam c * (|d| / kappaComb) ≤ lam c * (1 / 100 / 2.8) := by
    apply mul_le_mul_of_nonneg_left _ hlam0.le
    calc |d| / kappaComb ≤ (1 / 100) / kappaComb := div_le_div_of_nonneg_right hd kappaComb_pos.le
      _ ≤ 1 / 100 / 2.8 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); linarith
  nlinarith only [this, hlam0]

/-- `|χ'_1(d) - χ̃_1| ≤ λ`, Virasoro instance of `chi1Of_close`. -/
theorem chi1_close (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 →
    1 ≤ Nsplit P c → |chi1 P c d - chiTilde P c 1| ≤ lam c := by
  obtain ⟨c1, hc1, h⟩ := chi1Of_close virasoroOuterTipDatum P
  refine ⟨max c1 1, hc1.trans (le_max_left _ _), fun c hc d hd hN => ?_⟩
  have hc0 : 0 < c := by have := (le_max_right c1 1).trans hc; linarith
  have := h c ((le_max_left _ _).trans hc) d hd hN
  rwa [chi1Of_virasoro, chiTildeOf_virasoro P c 1 (chiSh_spec_half P hc0 (by norm_num)).1.le] at this

/-- **The sum clause of `E1`**: `|χ'_1 - χ^sh_1| + ∑_{k=2}^{2N} |χ̃_k - χ^sh_k| ≤ Cλ` (`ν_0 ≤ k_tip/10`, `ν_0 < 1`, `|d| ≤ 1/100`, `c` large). -/
theorem chi_sumOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ C : ℝ, 0 < C ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 →
      |chi1Of D P c d - chiShOf D.toOuterStripDatum P c 1| + ∑ k ∈ Finset.Icc 2 (2 * Nsplit P c), |chiTildeOf D P c (k : ℝ) - chiShOf D.toOuterStripDatum P c (k : ℝ)| ≤
        C * lam c := by
  obtain ⟨C, hC, c1t, hc1t, hT⟩ := taperOf_zeroth D P hν
  obtain ⟨c1c, hc1c, hcl⟩ := chi1Of_close D P
  have hν0 := P.ν0_pos
  have hν1 := P.ν0_lt_one
  have hS : Summable (fun k : ℕ => ((k : ℕ) : ℝ) ^ (-(4 / 3) : ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
  set S : ℝ := ∑' k : ℕ, ((k : ℕ) : ℝ) ^ (-(4 / 3) : ℝ) with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg (fun k => Real.rpow_nonneg (Nat.cast_nonneg k) _)
  refine ⟨C * (S + 8) + 2, by positivity, max (max c1t c1c) (2 / P.ν0 + 1), ?_, fun c hc d hd => ?_⟩
  · exact le_trans hc1t (le_max_of_le_left (le_max_left _ _))
  have hct : c1t ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcc : c1c ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcν : 2 / P.ν0 ≤ c := by have := (le_max_right _ _).trans hc; linarith
  have hc1 : 1 ≤ c := hc1t.trans hct
  have hc0 : 0 < c := by linarith
  obtain ⟨hN1, -⟩ := nsplit_ge P hcν
  have hN1' : 1 ≤ Nsplit P c := by exact_mod_cast hN1
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  -- first site
  have h1 : |chi1Of D P c d - chiShOf D.toOuterStripDatum P c 1| ≤ (C * 2 + 1) * lam c := by
    have a := hcl c hcc d hd hN1'
    have b := hT c hct 1 le_rfl (by linarith)
    simp only [Real.one_rpow, mul_one] at b
    have hc23 : c ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
    have : C * lam c * (1 + c ^ (-(2 / 3) : ℝ)) ≤ C * lam c * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc |chi1Of D P c d - chiShOf D.toOuterStripDatum P c 1| ≤ |chi1Of D P c d - chiTildeOf D P c 1| + |chiTildeOf D P c 1 - chiShOf D.toOuterStripDatum P c 1| := abs_sub_le _ _ _
      _ ≤ lam c + C * lam c * 2 := by linarith only [a, b, this]
      _ = (C * 2 + 1) * lam c := by ring
  -- the sum
  have hNle : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hterm : ∀ k ∈ Finset.Icc 2 (2 * Nsplit P c), |chiTildeOf D P c (k : ℝ) - chiShOf D.toOuterStripDatum P c (k : ℝ)| ≤
      C * lam c * (((k : ℕ) : ℝ) ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * ((k : ℕ) : ℝ) ^ (-(2 / 3) : ℝ)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact hT c hct (k : ℝ) (by exact_mod_cast (by omega : 1 ≤ k)) (by exact_mod_cast hk.2)
  have hsub : Finset.Icc 2 (2 * Nsplit P c) ⊆ Finset.range (2 * Nsplit P c + 1) := by
    intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  have hsub1 : Finset.Icc 2 (2 * Nsplit P c) ⊆ Finset.Icc 1 (2 * Nsplit P c) := by
    intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  have hsum1 : ∑ k ∈ Finset.Icc 2 (2 * Nsplit P c), ((k : ℕ) : ℝ) ^ (-(4 / 3) : ℝ) ≤ S :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
      (hS.sum_le_tsum _ (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hsum2 : ∑ k ∈ Finset.Icc 2 (2 * Nsplit P c), ((k : ℕ) : ℝ) ^ (-(2 / 3) : ℝ) ≤ 3 * (2 * c) ^ (1 / 3 : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans ?_
    refine (sum_rpow_neg_two_thirds_le _).trans ?_
    have h2N : ((2 * Nsplit P c : ℕ) : ℝ) ≤ 2 * c := by
      push_cast
      nlinarith only [hNle, hν1, hc0]
    have := Real.rpow_le_rpow (Nat.cast_nonneg _) h2N (by norm_num : (0 : ℝ) ≤ 1 / 3)
    linarith only [this]
  have hsum3 : c ^ (-(2 / 3) : ℝ) * (3 * (2 * c) ^ (1 / 3 : ℝ)) ≤ 6 := by
    have h2 : (2 * c) ^ (1 / 3 : ℝ) ≤ 2 * c ^ (1 / 3 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hc0.le]
      have : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hc0.le _)
    have h3 : c ^ (-(2 / 3) : ℝ) * c ^ (1 / 3 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add hc0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
    have h4 : 0 ≤ c ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
    nlinarith only [h2, h3, h4, mul_le_mul_of_nonneg_left h2 h4]
  have hsumT : ∑ k ∈ Finset.Icc 2 (2 * Nsplit P c), |chiTildeOf D P c (k : ℝ) - chiShOf D.toOuterStripDatum P c (k : ℝ)| ≤
      C * lam c * (S + 6) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have : ∑ k ∈ Finset.Icc 2 (2 * Nsplit P c), ((k : ℕ) : ℝ) ^ (-(4 / 3) : ℝ) +
        c ^ (-(2 / 3) : ℝ) * ∑ k ∈ Finset.Icc 2 (2 * Nsplit P c), ((k : ℕ) : ℝ) ^ (-(2 / 3) : ℝ) ≤ S + 6 := by
      have := mul_le_mul_of_nonneg_left hsum2 (Real.rpow_nonneg hc0.le (-(2 / 3) : ℝ))
      linarith only [hsum1, hsum3, this]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  nlinarith only [h1, hsumT, mul_nonneg hC.le hlam0.le, mul_nonneg (mul_nonneg hC.le hlam0.le) hS0, hlam0]

/-- **The sum clause of `E1`**, Virasoro instance of `chi_sumOf`. -/
theorem chi_sum (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ C : ℝ, 0 < C ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 →
      |chi1 P c d - chiSh P c 1| + ∑ k ∈ Finset.Icc 2 (2 * Nsplit P c), |chiTilde P c (k : ℝ) - chiSh P c (k : ℝ)| ≤
        C * lam c := by
  obtain ⟨C, hC, c1, hc1, h⟩ := chi_sumOf virasoroOuterTipDatum P hν
  refine ⟨C, hC, max c1 1, hc1.trans (le_max_left _ _), fun c hc d hd => ?_⟩
  have hc0 : 0 < c := by have := (le_max_right c1 1).trans hc; linarith
  have := h c ((le_max_left _ _).trans hc) d hd
  rw [chi1Of_virasoro] at this
  refine le_of_eq_of_le ?_ this
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    rw [Finset.mem_Icc] at hk; exact_mod_cast (by omega : 1 ≤ k)
  rw [chiTildeOf_virasoro P c (k : ℝ) (chiSh_spec_half P hc0 (by linarith)).1.le]
  rfl

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.chi1Of_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chi1Of_close

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.chi_sumOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chi_sumOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.chi_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chi_sum

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.tauHatInvOf_lip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHatInvOf_lip

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.tauHatInv_lip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHatInv_lip

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
