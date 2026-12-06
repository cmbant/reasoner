module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6AsmIdx
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TipRule
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6WidthCorr
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6HoleStitch
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6LogSplit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6S5Tilde
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Quant
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Xsplit

/-!
# FIVE-U package E6, step S8 (N3): the logarithm of the Blaschke comb at the cell node

`log_assembly`: for `c` large, `|d| ≤ min(1/100, D_d c^{-1/3})`, `x ≥ x_split` in the cell `n ≥ N_split` of `χ̃` with
`cos 2πς ≠ 1`, `x ≠ χ̃_k`, and widths `e_k` that vanish below `N_split/2 + 1`, satisfy `e_k² ≤ 4 xj1(k)²` above, and equal
`cmbW_k (1 + θ_k)` in the window `[n - j, n + j]` (`j = ⌊c/log c⌋`):
`BDw P c d e x = r > 0` with
`|log r - Θ(x) - (-(3/2) f(ξ_*) + ε_tip(c,x) + holeEuler)| ≤ K log c/c + 2|θ_n| + C_θ · thetaCost`.
Inputs: `log_comb_decomp` (`K₁ = ⌊N/R'⌋ - 1`, `M = n + (n-1)/2`), `tip_sum_core` (via `tip_window`, to avoid the
`M`-before-`R` quantifier order of `tip_sum_rule`), `thetaPot_split`, `s5_chiTilde` (`q = 2R'`), `hole_stitch` (`k₀ = K₁ + 1`),
`width_corr`.  Class: proved.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap.Upper.Comb UpperDesign UpperE1

/-- Tail difference of two integrands that agree beyond `b`. -/
lemma int_tail_diff {F G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hF : IntegrableOn F (Ioi a))
    (hG : IntegrableOn G (Ioi a)) (heq : ∀ t, b < t → F t = G t) :
    (∫ t in Ioi a, F t) - (∫ t in Ioi a, G t) = ∫ t in a..b, (F t - G t) := by
  have hs : Ioc a b ∪ Ioi b = Ioi a := Ioc_union_Ioi_eq_Ioi hab
  have hd : Disjoint (Ioc a b) (Ioi b) := Ioc_disjoint_Ioi le_rfl
  have hFb : IntegrableOn F (Ioc a b) := hF.mono_set (Ioc_subset_Ioi_self)
  have hGb : IntegrableOn G (Ioc a b) := hG.mono_set (Ioc_subset_Ioi_self)
  have hFc : IntegrableOn F (Ioi b) := hF.mono_set (Ioi_subset_Ioi hab)
  have hGc : IntegrableOn G (Ioi b) := hG.mono_set (Ioi_subset_Ioi hab)
  have h1 : ∫ t in Ioi a, F t = (∫ t in Ioc a b, F t) + ∫ t in Ioi b, F t := by
    rw [← setIntegral_union hd measurableSet_Ioi hFb hFc, hs]
  have h2 : ∫ t in Ioi a, G t = (∫ t in Ioc a b, G t) + ∫ t in Ioi b, G t := by
    rw [← setIntegral_union hd measurableSet_Ioi hGb hGc, hs]
  have h3 : ∫ t in Ioi b, F t = ∫ t in Ioi b, G t :=
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => heq t ht)
  rw [h1, h2, h3, intervalIntegral.integral_of_le hab, integral_sub hFb hGb]
  ring

/-- Splitting `∫_{Ioi 1} = ∫_1^{a0} + ∫_{Ioi a0}`. -/
lemma int_Ioi_split {G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hG : IntegrableOn G (Ioi a)) :
    ∫ t in Ioi a, G t = (∫ t in a..b, G t) + ∫ t in Ioi b, G t := by
  have hs : Ioc a b ∪ Ioi b = Ioi a := Ioc_union_Ioi_eq_Ioi hab
  have hd : Disjoint (Ioc a b) (Ioi b) := Ioc_disjoint_Ioi le_rfl
  rw [intervalIntegral.integral_of_le hab, ← setIntegral_union hd measurableSet_Ioi
    (hG.mono_set Ioc_subset_Ioi_self) (hG.mono_set (Ioi_subset_Ioi hab)), hs]

set_option maxHeartbeats 1000000 in
theorem log_assemblyOf (D : OuterStrip.OuterTipDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) (Dd : ℝ) (hDd : 0 ≤ Dd) :
    ∃ K Cθ Kq : ℝ, 0 ≤ K ∧ 0 ≤ Cθ ∧ 0 ≤ Kq ∧ ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 →
    |d| ≤ Dd * c ^ (-(1 / 3) : ℝ) → ∀ x : ℝ, xsplitOf D P.toCutoffParams c ≤ x →
    ∀ n : ℕ, (Nsplit P.toCutoffParams c : ℝ) ≤ n →
      chiTildeOf D P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTildeOf D P.toCutoffParams c ((n : ℝ) + 1 / 2) →
      Real.cos (2 * π * ((chiTildeOf D P.toCutoffParams c n - x) / deriv (chiTildeOf D P.toCutoffParams c) n)) ≠ 1 →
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
        (∀ m ∈ Finset.Icc 1 ⌊c / Real.log c⌋₊, 0 ≤ 1 + θ ((n : ℝ) + m) ∧ 0 ≤ 1 + θ ((n : ℝ) - m)) →
        (∀ k : ℕ, x ≠ chiTildeOf D P.toCutoffParams c ((k + 2 : ℕ) : ℝ)) →
        ∃ r : ℝ, 0 < r ∧ BDwOf D P c d e (x : ℂ) = (r : ℂ) ∧
          |Real.log r - thetaPotOf D.toOuterStripDatum P.toCutoffParams c x -
              (-(3 / 2) * realLogT x xiStar + epsTip c x + holeEulerOf D P c x n)| ≤
            K * (Real.log c / c) + 2 * |θ (n : ℝ)| + Cθ * thetaCostOf D P c n ⌊c / Real.log c⌋₊ θ + Kq * S := by
  have hν0 : 0 < P0.ν0 := P0.ν0_pos
  obtain ⟨R, r0, c1w, hR1, hr0, hc1w, hwin⟩ := tip_windowOf D P0 hν
  set R' : ℝ := max R 4 with hR'
  have hR'4 : 4 ≤ R' := le_max_right _ _
  have hRR' : R ≤ R' := le_max_left _ _
  set M : ℝ := max 1 (2 * R' / P0.ν0) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMR : 2 * R' ≤ M * P0.ν0 := by
    have : 2 * R' / P0.ν0 ≤ M := le_max_right _ _
    rwa [div_le_iff₀ hν0] at this
  obtain ⟨Ct, c1t, hCt, hc1t, hcore⟩ := tip_sum_coreOf D P0 hν M hM1 Dd r0 hDd hr0
  obtain ⟨c1k, hc1k, hk1⟩ := k1_params P0.ν0 R' M hν0 hR'4 hM1 hMR
  obtain ⟨Ks, c1s, hKs, hc1s, hs5⟩ := s5_chiTildeOf D P0 hν (2 * R') (by linarith)
  obtain ⟨Kh, Cθ, hKh, hCθ, hhole'⟩ := hole_stitchOf D P0 hν
  obtain ⟨Kw, Kq, hKw, hKq, hwc'⟩ := width_corrOf D P0 hν
  obtain ⟨c1q, hc1q, hq⟩ := thetaPotOf_split D.toOuterStripDatum P0
  obtain ⟨A, c1z, hA, hc1z, hsize⟩ := s1_size_lowOf D P0 hν
  obtain ⟨rx, hrx, c1x, hc1x, hxs⟩ := xsplit_geOf D P0 hν
  refine ⟨Ct + 2 * Ks + Kh + Kw, Cθ, Kq, by positivity, hCθ, hKq, fun P hP => ?_⟩
  subst hP
  obtain ⟨c1h, hc1h, hhole⟩ := hhole' P rfl
  obtain ⟨c1wc, hc1wc, hwc⟩ := hwc' P rfl
  refine ⟨max (max (max (max c1w c1t) (max c1k c1s)) (max (max c1h c1wc) (max c1q c1z)))
    (max c1x (max (32 * A + 1) (max (2 / P.ν0) 3))), ?_, ?_⟩
  · exact le_trans hc1w (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))
  intro c hc d hd hdD x hx n hnN hx1 hx2 hcos e θ S hE0 hS1 hS2 hE1 hE3 hθn hθpos hne
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hcw, hct⟩, hck, hcs⟩, ⟨hch, hcwc⟩, hcq, hcz⟩, hcx, hcA, hc2, hc3⟩ := hc
  have hc0 : 0 < c := by linarith
  have hlogc : 1 ≤ Real.log c := (Real.le_log_iff_exp_le hc0).mpr (by linarith [Real.exp_one_lt_d9])
  set T : ℝ := Real.log c / c with hT
  have h1c : c⁻¹ ≤ T := by
    rw [hT, inv_eq_one_div]; exact div_le_div_of_nonneg_right hlogc hc0.le
  set P0 := P.toCutoffParams with hP0
  have hNge := nsplit_ge P0 (by linarith : 2 / P.ν0 ≤ c)
  set N : ℕ := Nsplit P0 c with hN
  have hN1 : P.ν0 * c - 1 < (N : ℝ) := by
    unfold Nsplit at hN; rw [hN]; exact Nat.sub_one_lt_floor _
  have hN2 : (N : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  obtain ⟨K1, hK12, hRK, hcM, ha0lo, ha0hi, hlogK, h4K⟩ := hk1 c hck N hN1 hN2
  have hRK' : R * ((K1 : ℝ) + 1) ≤ N := le_trans (mul_le_mul_of_nonneg_right hRR' (by positivity)) hRK
  have hN12 : 12 ≤ N := by omega
  have hnN' : N ≤ n := by exact_mod_cast hnN
  have hxξ : xiStar < x := by
    have := hxs c hcx; linarith
  obtain ⟨Wt, hKN, hW1, hW2, hW3, hW4, hW5⟩ := hwin c hcw K1 hK12 hRK' x hx
  have htip := hcore c hct K1 hK12 hKN hcM d hd hdD x Wt hW1 hW2 hW3 hW4 (hW5 d hd)
  have hchi1 : chi1Of D P0 c d < x := by linarith [hW5 d hd]
  have hj1 : c / Real.log c ≤ ((K1 + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
  obtain ⟨hFint, hhs⟩ := hhole c hch θ x hxξ n hnN hx1 hx2 hcos hθpos (K1 + 1) (by omega) hj1 (by omega)
  have ea : ((K1 + 1 : ℕ) : ℝ) - 1 / 2 = (K1 : ℝ) + 1 / 2 := by push_cast; ring
  rw [ea] at hFint hhs
  obtain ⟨hsumm, hwc'⟩ := hwc c hcwc x hxξ n hnN hx1 hx2 e θ S hE0 hS1 hS2 hE1 hE3 hθn hne
  -- the width bound `|e k| ≤ 1/8`
  have h8 : ∀ k : ℕ, |e k| ≤ 1 / 8 := by
    intro k
    by_cases hk : k < N / 2 + 1
    · exact hE0 k hk
    · replace hk := not_lt.1 hk
      have hk4 : P.ν0 * c / 4 ≤ (k : ℝ) := by
        have : ((N / 2 + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
        have h2 : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : N ≤ 2 * (N / 2) + 1)
        push_cast at this
        have : 2 ≤ P.ν0 * c := by
          have := (div_le_iff₀ hν0).1 hc2; linarith
        nlinarith only [hN1, h2, ‹((N / 2 : ℕ) : ℝ) + 1 ≤ k›, this]
      obtain ⟨h0, h1, -, h3, -⟩ := hsize c hcz (k : ℝ) hk4
      have hx2' := hE1 k hk
      have hxj : xj1Of D.toOuterStripDatum P0 c (k : ℝ) ≤ 2 * (A / c) := by linarith
      have hxj0 : 0 ≤ xj1Of D.toOuterStripDatum P0 c (k : ℝ) := h0.le
      have hAc : 0 ≤ A / c := by positivity
      have h32 : 2 * (A / c) ≤ 1 / 16 := by
        rw [mul_div_assoc', div_le_iff₀ hc0]; linarith
      have hsq : e k ^ 2 ≤ (1 / 8) ^ 2 := by
        have : xj1Of D.toOuterStripDatum P0 c (k : ℝ) ^ 2 ≤ (1 / 16) ^ 2 := by
          apply pow_le_pow_left₀ hxj0; linarith
        nlinarith only [hx2', this]
      exact abs_le_of_sq_le_sq' hsq (by norm_num) |>.elim (fun a b => abs_le.2 ⟨a, b⟩)
  obtain ⟨r, hr0, hr, hlog⟩ := log_comb_decompOf D (x0 := xiStar) xiStar_pos P hc0 d e h8 hxξ.le hchi1 hsumm hne
    (by omega : 1 ≤ K1) (by omega : K1 ≤ n + (n - 1) / 2)
  refine ⟨r, hr0, hr, ?_⟩
  -- integrals
  obtain ⟨hint, hthe⟩ := hq c hcq x
  have ha1 : (1 : ℝ) ≤ (K1 : ℝ) + 1 / 2 := by
    have : (2 : ℝ) ≤ K1 := by exact_mod_cast hK12
    linarith
  have ha2 : (K1 : ℝ) + 1 / 2 ≤ 2 * (N : ℝ) := by linarith
  have hIS := int_Ioi_split ha1 hint
  have hFi : IntegrableOn (fun t : ℝ => realLogT x (chiTildeOf D P0 c t)) (Ioi ((K1 : ℝ) + 1 / 2)) :=
    hFint.mono_set Ioi_subset_Ici_self
  have hJ := int_tail_diff (F := fun t : ℝ => realLogT x (chiTildeOf D P0 c t))
    (G := fun t : ℝ => realLogT x (chiShOf D.toOuterStripDatum P0 c t)) ha2 hFi
    (hint.mono_set (Ioi_subset_Ioi ha1)) (fun t ht => by
      have : chiTildeOf D P0 c t = chiShOf D.toOuterStripDatum P0 c t := by
        unfold chiTildeOf
        rw [ite_eq_right (not_le.mpr (by linarith))]
      simp only [this])
  have hs5' := hs5 c hcs x hxξ.le ((K1 : ℝ) + 1 / 2) ha0lo ha0hi
  have htail : ∀ m : ℕ, realLogT x (chiTildeOf D P0 c (((n + (n - 1) / 2 + 1 + m : ℕ) : ℝ))) =
      realLogT x (chiTildeOf D P0 c (((n + (n - 1) / 2 + 1 : ℕ) : ℝ) + m)) := fun m => by push_cast; ring_nf
  have htsum : ∑' m : ℕ, realLogT x (chiTildeOf D P0 c (((n + (n - 1) / 2 + 1 + m : ℕ) : ℝ))) =
      ∑' m : ℕ, realLogT x (chiTildeOf D P0 c (((n + (n - 1) / 2 + 1 : ℕ) : ℝ) + m)) := tsum_congr htail
  rw [hlog, htsum]
  rw [hthe]
  have e1 := abs_le.1 htip
  have e2 := abs_le.1 hhs
  have e3 := abs_le.1 hwc'
  have e4 := abs_le.1 hs5'
  have hCtT : Ct * c⁻¹ ≤ Ct * T := mul_le_mul_of_nonneg_left h1c hCt
  rw [abs_le]
  constructor <;> nlinarith only [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, hIS, hJ, hCtT, hKs, hKh, hKw, hCt, hKq]

theorem log_assembly (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) (Dd : ℝ) (hDd : 0 ≤ Dd) :
    ∃ K Cθ Kq : ℝ, 0 ≤ K ∧ 0 ≤ Cθ ∧ 0 ≤ Kq ∧ ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 →
    |d| ≤ Dd * c ^ (-(1 / 3) : ℝ) → ∀ x : ℝ, xsplit P.toCutoffParams c ≤ x →
    ∀ n : ℕ, (Nsplit P.toCutoffParams c : ℝ) ≤ n →
      chiTilde P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTilde P.toCutoffParams c ((n : ℝ) + 1 / 2) →
      Real.cos (2 * π * ((chiTilde P.toCutoffParams c n - x) / deriv (chiTilde P.toCutoffParams c) n)) ≠ 1 →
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
        (∀ m ∈ Finset.Icc 1 ⌊c / Real.log c⌋₊, 0 ≤ 1 + θ ((n : ℝ) + m) ∧ 0 ≤ 1 + θ ((n : ℝ) - m)) →
        (∀ k : ℕ, x ≠ chiTilde P.toCutoffParams c ((k + 2 : ℕ) : ℝ)) →
        ∃ r : ℝ, 0 < r ∧ BDw P c d e (x : ℂ) = (r : ℂ) ∧
          |Real.log r - thetaPot P.toCutoffParams c x -
              (-(3 / 2) * realLogT x xiStar + epsTip c x + holeEuler P c x n)| ≤
            K * (Real.log c / c) + 2 * |θ (n : ℝ)| + Cθ * thetaCost P c n ⌊c / Real.log c⌋₊ θ + Kq * S := by
  obtain ⟨K, Cθ, Kq, hK, hCθ, hKq, h⟩ := log_assemblyOf OuterStrip.virasoroOuterTipDatum P0 hν Dd hDd
  refine ⟨K, Cθ, Kq, hK, hCθ, hKq, fun P hP => ?_⟩
  obtain ⟨c1, hc1, hc⟩ := h P hP
  refine ⟨c1, hc1, fun c hcc d hd hdD x hx n hnN hx1 hx2 hcos e θ S hE0 hS1 hS2 hE1 hE3 hθn hθpos hne => ?_⟩
  have hc0 : 0 < c := by linarith
  have hfun := chiTildeOf_virasoro_fun P.toCutoffParams hc0
  have hx' : xsplitOf OuterStrip.virasoroOuterTipDatum P.toCutoffParams c ≤ x := by rwa [xsplitOf_virasoro_pos P.toCutoffParams hc0]
  have hE3' : ∀ k : ℕ, n - ⌊c / Real.log c⌋₊ ≤ k → k ≤ n + ⌊c / Real.log c⌋₊ →
      e k ^ 2 = cmbWOf OuterStrip.virasoroOuterTipDatum P c (k : ℝ) * (1 + θ (k : ℝ)) := by
    intro k h1 h2; rw [cmbWOf_virasoro P hc0]; exact hE3 k h1 h2
  obtain ⟨r, hr0, hBD, hlog⟩ := hc c hcc d hd hdD x hx' n hnN (by simpa only [hfun] using hx1) (by simpa only [hfun] using hx2)
    (by simpa only [hfun] using hcos) e θ S hE0 (by simpa only [hfun] using hS1) (by simpa only [hfun] using hS2)
    hE1 hE3' hθn hθpos (by simpa only [hfun] using hne)
  rw [BDwOf_virasoro P hc0] at hBD
  rw [holeEulerOf_virasoro P hc0, thetaCostOf_virasoro P hc0] at hlog
  exact ⟨r, hr0, hBD, hlog⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.log_assembly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_assembly

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
