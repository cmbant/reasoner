module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7CellTotal
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Below
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7SigmaCell

/-!
# FIVE-U package E7, part 39: the pointwise bound for the site sum on the window (E7.7p)

`xiDet_sum_window`: for `x` in the window `[ξ_* - ρ, x_split]`, not a site, `|Σ_{k=2}^{2N} Ξ_k(x)| ≤ C (λ (1 + |σ̂ x|)^{-1/2} + 1/c)`
(the pointwise clause of `E7` for `Ξ` off the sites).  The lobe and the first cell use `xiDet_sum_below` (`≤ C/c`), the cells
`n ≥ 2` use `xiDet_cell_total`; the conversion `λ n^{-1/3} ≤ C λ (1 + |σ̂ x|)^{-1/2}` uses the size of
`σ̂` on a cell from `sigmaHat_cell_le`.  Class: proved.
-/

@[expose] public section

open Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1

lemma cell_index (f : ℝ → ℝ) (N : ℕ) (hN : 2 ≤ N) (x : ℝ) (h1 : f (3 / 2) ≤ x) (h2 : x ≤ f ((N : ℝ) + 1 / 2)) :
    ∃ n : ℕ, 2 ≤ n ∧ n ≤ N ∧ f ((n : ℝ) - 1 / 2) ≤ x ∧ x ≤ f ((n : ℝ) + 1 / 2) := by
  have hex : ∃ j : ℕ, x ≤ f ((j : ℝ) + 2 + 1 / 2) := by
    refine ⟨N - 2, ?_⟩
    have : ((N - 2 : ℕ) : ℝ) + 2 = N := by
      rw [Nat.cast_sub hN]; push_cast; ring
    rw [this]; exact h2
  classical
  set j0 := Nat.find hex with hj0
  have hQ : x ≤ f ((j0 : ℝ) + 2 + 1 / 2) := Nat.find_spec hex
  have hle : j0 ≤ N - 2 := Nat.find_min' hex (by
    have : ((N - 2 : ℕ) : ℝ) + 2 = N := by
      rw [Nat.cast_sub hN]; push_cast; ring
    rw [this]; exact h2)
  refine ⟨j0 + 2, by omega, by omega, ?_, by push_cast; linarith⟩
  rcases Nat.eq_zero_or_pos j0 with h | h
  · rw [h]; norm_num; norm_num at h1; exact h1
  · have hnot := Nat.find_min hex (show j0 - 1 < j0 by omega)
    push Not at hnot
    have e : (((j0 - 1 : ℕ) : ℝ) + 2 + 1 / 2) = ((j0 + 2 : ℕ) : ℝ) - 1 / 2 := by
      rw [Nat.cast_sub h]; push_cast; ring
    rw [e] at hnot
    exact hnot.le

lemma pow_conv {n s Cσ : ℝ} (hn : 1 ≤ n) (hCσ : 0 ≤ Cσ) (hs0 : 0 ≤ s) (hs : s ≤ Cσ * n ^ (2 / 3 : ℝ)) :
    n ^ (-(1 / 3) : ℝ) ≤ (1 + Cσ) ^ (1 / 2 : ℝ) * (1 + s) ^ (-(1 / 2) : ℝ) := by
  have hn0 : 0 < n := by linarith
  have hu : 1 ≤ n ^ (2 / 3 : ℝ) := Real.one_le_rpow hn (by norm_num)
  have h1 : 1 + s ≤ (1 + Cσ) * n ^ (2 / 3 : ℝ) := by nlinarith only [hs, hu, hCσ]
  have h2 : ((1 + Cσ) * n ^ (2 / 3 : ℝ)) ^ (-(1 / 2) : ℝ) ≤ (1 + s) ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) h1 (by norm_num)
  rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hn0.le] at h2
  have e1 : (1 + Cσ) ^ (-(1 / 2) : ℝ) * n ^ (2 / 3 * -(1 / 2) : ℝ) = (1 + Cσ) ^ (-(1 / 2) : ℝ) * n ^ (-(1 / 3) : ℝ) := by
    norm_num
  rw [e1] at h2
  have hp : 0 < (1 + Cσ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have e2 : (1 + Cσ) ^ (1 / 2 : ℝ) * (1 + Cσ) ^ (-(1 / 2) : ℝ) = 1 := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  calc n ^ (-(1 / 3) : ℝ) = ((1 + Cσ) ^ (1 / 2 : ℝ) * (1 + Cσ) ^ (-(1 / 2) : ℝ)) * n ^ (-(1 / 3) : ℝ) := by
        rw [e2, one_mul]
    _ = (1 + Cσ) ^ (1 / 2 : ℝ) * ((1 + Cσ) ^ (-(1 / 2) : ℝ) * n ^ (-(1 / 3) : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hp.le

theorem xiDet_sum_window : ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs →
    Km P.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce : ℝ, ∃ ρ C c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 ≤ C ∧ 1 ≤ c1 ∧
      ∀ c : ℝ, c1 ≤ c → HeightHyps P Ce c → ∀ x : ℝ, xiStar - ρ ≤ x → x ≤ xsplit P.toCutoffParams c →
        (∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → x ≠ chiTilde P.toCutoffParams c k) →
        |∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDet P c k x| ≤
          C * (lam c * (1 + |sigmaHat P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ) + c⁻¹) := by
  obtain ⟨νs, hνs, hνs10, Km, htot⟩ := xiDet_cell_total
  refine ⟨νs, hνs, hνs10, Km, fun P hP hK hCI Ce => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hP.trans hνs10
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  obtain ⟨Ct, c1t, hCt, hc1t, ht⟩ := htot P hP hK hCI Ce
  obtain ⟨ρb, Cb, c1b, hρb, hρbξ, hCb, hc1b, hb⟩ := xiDet_sum_below P hν (Ce := Ce)
  obtain ⟨Cσ, c1σ, hCσ, hc1σ, hσ⟩ := sigmaHat_cell_le P.toCutoffParams hν
  obtain ⟨ρs, c1s, hρs, hρsξ, hc1s, hsig⟩ := sigmaHat_le_iff P.toCutoffParams
  obtain ⟨c1R, hc1R, hSr⟩ := UpperE1.S_range P.toCutoffParams
  obtain ⟨Bt, Kw, hBt, hKw, c1T, hc1T, htd⟩ := tilde_derivs P.toCutoffParams hν
  obtain ⟨Lg, c1l, hLg, hc1l, hgap⟩ := chiTilde_gap P.toCutoffParams hν
  have hp0 : 0 ≤ (1 + Cσ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  refine ⟨ρb, Cb + Ct * (1 + Cσ) ^ (1 / 2 : ℝ) + Ct,
    max (max (max c1t c1b) (max c1σ c1s)) (max (max c1R c1T) (max c1l (4 / P.ν0))), hρb, hρbξ, by positivity, ?_, ?_⟩
  · have := le_max_left c1t c1b
    have := le_max_left (max c1t c1b) (max c1σ c1s)
    have := le_max_left (max (max c1t c1b) (max c1σ c1s)) (max (max c1R c1T) (max c1l (4 / P.ν0)))
    linarith
  intro c hc hH x hxlo hxhi hxs
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hct, hcb⟩, hcσ, hcs⟩, ⟨hcR, hcT⟩, hcl, hcν⟩ := hc
  have hc1 : 1 ≤ c := le_trans hc1t hct
  have hc0 : 0 < c := by linarith
  have hl0 := lam_pos7 hc0
  obtain ⟨hE1, hCe, hlow⟩ := hH
  set N := Nsplit P.toCutoffParams c with hN
  have hcN : 2 / P.ν0 ≤ c := by
    have : 2 / P.ν0 ≤ 4 / P.ν0 := div_le_div_of_nonneg_right (by norm_num) hν0.le
    linarith
  have hNge := nsplit_ge P.toCutoffParams hcN
  have hN4 : (2 : ℝ) ≤ N := by
    have : 4 ≤ P.ν0 * c := by rwa [div_le_iff₀ hν0, mul_comm] at hcν
    linarith [hNge.2]
  have hN2 : 2 ≤ N := by exact_mod_cast hN4
  have hNle : (N : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hr0 : 0 ≤ c⁻¹ := by positivity
  obtain ⟨t1, t2, t3, hCh, hbd, hk'⟩ := htd c hcT
  have hKc : 0 < Kw / c := by positivity
  have hchi : ∀ a : ℝ, 1 ≤ a → a ≤ 2 * N →
      xiStar < chiTilde P.toCutoffParams c a ∧ chiTilde P.toCutoffParams c a ≤ xiStar + 1 ∧
        tauHat P.toCutoffParams c (chiTilde P.toCutoffParams c a) = Sfun P.toCutoffParams c a := fun a h1 h2 => by
    obtain ⟨h, h', h'', -⟩ := hk' a h1 h2
    exact ⟨by linarith, h', h''⟩
  by_cases hlob : x ≤ chiTilde P.toCutoffParams c (3 / 2 : ℝ)
  · have h3 := hchi (3 / 2 : ℝ) (by norm_num) (by linarith)
    have hbb0 := hb c hcb hE1 hCe hlow x ⟨hxlo, by linarith [h3.2.1]⟩ hlob
    have hbb : |∑ k ∈ Icc 2 (2 * N), XiDet P c k x| ≤ Cb / c := (abs_sum_le_sum_abs _ _).trans hbb0
    have e : Cb / c = Cb * c⁻¹ := div_eq_mul_inv _ _
    rw [e] at hbb
    have hq : 0 ≤ lam c * (1 + |sigmaHat P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ) := by positivity
    have hfin : Cb * c⁻¹ ≤ (Cb + Ct * (1 + Cσ) ^ (1 / 2 : ℝ) + Ct) * (lam c * (1 + |sigmaHat P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ) + c⁻¹) := by
      nlinarith only [mul_nonneg hCb hq, mul_nonneg (mul_nonneg hCt hp0) hq, mul_nonneg hCt hq,
        mul_nonneg (mul_nonneg hCt hp0) hr0, mul_nonneg hCt hr0, hCb, hr0, hq, hbb]
    linarith [hbb, hfin]
  · push Not at hlob
    -- x ≤ χ̃(N + 1/2)
    have hxN : x ≤ chiTilde P.toCutoffParams c ((N : ℝ) + 1 / 2) := by
      have hg := hgap c hcl (N : ℝ) ((N : ℝ) + 1 / 2) (by linarith) (by linarith) (by linarith)
      have hβ : 0 < Lg * ((N : ℝ) + 1 / 2) ^ (1 / 3 : ℝ) := mul_pos hLg (Real.rpow_pos_of_pos (by linarith) _)
      have hpos : 0 < lam c * (((N : ℝ) + 1 / 2) - N) := mul_pos hl0 (by linarith)
      have : 0 < chiTilde P.toCutoffParams c ((N : ℝ) + 1 / 2) - chiTilde P.toCutoffParams c (N : ℝ) := by
        by_contra hneg
        push Not at hneg
        nlinarith only [hg, hpos, hβ, mul_nonneg hβ.le (neg_nonneg.2 hneg)]
      have hx' : x ≤ chiTilde P.toCutoffParams c (N : ℝ) := hxhi
      linarith
    obtain ⟨n, hn2, hnN, hL, hR⟩ := cell_index (chiTilde P.toCutoffParams c) N hN2 x hlob.le hxN
    have hnr : (n : ℝ) ≤ N := by exact_mod_cast hnN
    have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hT := ht c hct ⟨hE1, hCe, hlow⟩ n x hn2 hnN (hxs n hn2 (by omega)) hL hR
    have hs := hσ c hcσ n hn2 (by linarith) x hL hR
    -- σ̂ x ≥ 0
    have hy1 := hchi ((n : ℝ) - 1 / 2) (by linarith) (by linarith)
    have hSpos : 0 < Sfun P.toCutoffParams c ((n : ℝ) - 1 / 2) := by
      have hac : (n : ℝ) - 1 / 2 ≤ kTip / 4 * c := by
        have := mul_le_mul_of_nonneg_right hν hc0.le
        nlinarith only [hnr, hNle, this, hc0, hk]
      have := (hSr c hcR ((n : ℝ) - 1 / 2) (by linarith) hac).1
      linarith
    have hsg : 0 ≤ sigmaHat P.toCutoffParams c x := by
      have h := (hsig c hcs (chiTilde P.toCutoffParams c ((n : ℝ) - 1 / 2))
        ⟨by linarith [hy1.1, hρs], by linarith [hy1.2.1]⟩ x ⟨by linarith [hy1.1, hρs, hL], by linarith [hy1.1, hL, hR, (hchi ((n : ℝ) + 1 / 2) (by linarith) (by linarith)).2.1]⟩).1 hL
      have e : sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c ((n : ℝ) - 1 / 2)) =
          Sfun P.toCutoffParams c ((n : ℝ) - 1 / 2) / lam c := by
        unfold sigmaHat; rw [hy1.2.2]
      rw [e] at h
      exact le_trans (div_nonneg hSpos.le hl0.le) h
    have hpc := pow_conv (n := n) (s := sigmaHat P.toCutoffParams c x) (Cσ := Cσ) (by linarith) hCσ hsg hs
    rw [abs_of_nonneg hsg]
    set q := (1 + sigmaHat P.toCutoffParams c x) ^ (-(1 / 2) : ℝ) with hq
    have hq0 : 0 ≤ q := Real.rpow_nonneg (by linarith) _
    have h1 : lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ (1 + Cσ) ^ (1 / 2 : ℝ) * (lam c * q) := by
      have := mul_le_mul_of_nonneg_left hpc hl0.le
      nlinarith only [this]
    have hlq : 0 ≤ lam c * q := by positivity
    calc _ ≤ Ct * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹) := hT
      _ ≤ Ct * ((1 + Cσ) ^ (1 / 2 : ℝ) * (lam c * q) + c⁻¹) := mul_le_mul_of_nonneg_left (by linarith) hCt
      _ ≤ _ := by
        nlinarith only [mul_nonneg hCb hlq, mul_nonneg hCb hr0, mul_nonneg (mul_nonneg hCt hp0) hlq,
          mul_nonneg hCt hlq, mul_nonneg hCt hr0, mul_nonneg (mul_nonneg hCt hp0) hr0]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_sum_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_sum_window

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem xiDet_sum_windowOf (D : UpperDatum) : ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs →
    Km P.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce : ℝ, ∃ ρ C c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 ≤ C ∧ 1 ≤ c1 ∧
      ∀ c : ℝ, c1 ≤ c → HeightHypsOf D P Ce c → ∀ x : ℝ, xiStar - ρ ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c →
        (∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c k) →
        |∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDetOf D P c k x| ≤
          C * (lam c * (1 + |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ) + c⁻¹) := by
  obtain ⟨νs, hνs, hνs10, Km, htot⟩ := xiDet_cell_totalOf D
  refine ⟨νs, hνs, hνs10, Km, fun P hP hK hCI Ce => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hP.trans hνs10
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  obtain ⟨Ct, c1t, hCt, hc1t, ht⟩ := htot P hP hK hCI Ce
  obtain ⟨ρb, Cb, c1b, hρb, hρbξ, hCb, hc1b, hb⟩ := xiDet_sum_belowOf D P hν (Ce := Ce)
  obtain ⟨Cσ, c1σ, hCσ, hc1σ, hσ⟩ := sigmaHat_cell_leOf D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨ρs, c1s, hρs, hρsξ, hc1s, hsig⟩ := sigmaHat_le_iffOf D.toOuterTipDatum P.toCutoffParams
  obtain ⟨c1R, hc1R, hSr⟩ := UpperE1.S_rangeOf D.toOuterTipDatum P.toCutoffParams
  obtain ⟨Bt, Kw, hBt, hKw, c1T, hc1T, htd⟩ := tilde_derivsOf D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨Lg, c1l, hLg, hc1l, hgap⟩ := chiTilde_gapOf D.toOuterTipDatum P.toCutoffParams hν
  have hp0 : 0 ≤ (1 + Cσ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  refine ⟨ρb, Cb + Ct * (1 + Cσ) ^ (1 / 2 : ℝ) + Ct,
    max (max (max c1t c1b) (max c1σ c1s)) (max (max c1R c1T) (max c1l (4 / P.ν0))), hρb, hρbξ, by positivity, ?_, ?_⟩
  · have := le_max_left c1t c1b
    have := le_max_left (max c1t c1b) (max c1σ c1s)
    have := le_max_left (max (max c1t c1b) (max c1σ c1s)) (max (max c1R c1T) (max c1l (4 / P.ν0)))
    linarith
  intro c hc hH x hxlo hxhi hxs
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hct, hcb⟩, hcσ, hcs⟩, ⟨hcR, hcT⟩, hcl, hcν⟩ := hc
  have hc1 : 1 ≤ c := le_trans hc1t hct
  have hc0 : 0 < c := by linarith
  have hl0 := lam_pos7 hc0
  obtain ⟨hE1, hCe, hlow⟩ := hH
  set N := Nsplit P.toCutoffParams c with hN
  have hcN : 2 / P.ν0 ≤ c := by
    have : 2 / P.ν0 ≤ 4 / P.ν0 := div_le_div_of_nonneg_right (by norm_num) hν0.le
    linarith
  have hNge := nsplit_ge P.toCutoffParams hcN
  have hN4 : (2 : ℝ) ≤ N := by
    have : 4 ≤ P.ν0 * c := by rwa [div_le_iff₀ hν0, mul_comm] at hcν
    linarith [hNge.2]
  have hN2 : 2 ≤ N := by exact_mod_cast hN4
  have hNle : (N : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hr0 : 0 ≤ c⁻¹ := by positivity
  obtain ⟨t1, t2, t3, hCh, hbd, hk'⟩ := htd c hcT
  have hKc : 0 < Kw / c := by positivity
  have hchi : ∀ a : ℝ, 1 ≤ a → a ≤ 2 * N →
      xiStar < chiTildeOf D.toOuterTipDatum P.toCutoffParams c a ∧ chiTildeOf D.toOuterTipDatum P.toCutoffParams c a ≤ xiStar + 1 ∧
        tauHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c a) = SfunOf D.toOuterTipDatum P.toCutoffParams c a := fun a h1 h2 => by
    obtain ⟨h, h', h'', -⟩ := hk' a h1 h2
    exact ⟨by linarith, h', h''⟩
  by_cases hlob : x ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (3 / 2 : ℝ)
  · have h3 := hchi (3 / 2 : ℝ) (by norm_num) (by linarith)
    have hbb0 := hb c hcb hE1 hCe hlow x ⟨hxlo, by linarith [h3.2.1]⟩ hlob
    have hbb : |∑ k ∈ Icc 2 (2 * N), XiDetOf D P c k x| ≤ Cb / c := (abs_sum_le_sum_abs _ _).trans hbb0
    have e : Cb / c = Cb * c⁻¹ := div_eq_mul_inv _ _
    rw [e] at hbb
    have hq : 0 ≤ lam c * (1 + |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ) := by positivity
    have hfin : Cb * c⁻¹ ≤ (Cb + Ct * (1 + Cσ) ^ (1 / 2 : ℝ) + Ct) * (lam c * (1 + |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x|) ^ (-(1 / 2) : ℝ) + c⁻¹) := by
      nlinarith only [mul_nonneg hCb hq, mul_nonneg (mul_nonneg hCt hp0) hq, mul_nonneg hCt hq,
        mul_nonneg (mul_nonneg hCt hp0) hr0, mul_nonneg hCt hr0, hCb, hr0, hq, hbb]
    linarith [hbb, hfin]
  · push Not at hlob
    -- x ≤ χ̃(N + 1/2)
    have hxN : x ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((N : ℝ) + 1 / 2) := by
      have hg := hgap c hcl (N : ℝ) ((N : ℝ) + 1 / 2) (by linarith) (by linarith) (by linarith)
      have hβ : 0 < Lg * ((N : ℝ) + 1 / 2) ^ (1 / 3 : ℝ) := mul_pos hLg (Real.rpow_pos_of_pos (by linarith) _)
      have hpos : 0 < lam c * (((N : ℝ) + 1 / 2) - N) := mul_pos hl0 (by linarith)
      have : 0 < chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((N : ℝ) + 1 / 2) - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (N : ℝ) := by
        by_contra hneg
        push Not at hneg
        nlinarith only [hg, hpos, hβ, mul_nonneg hβ.le (neg_nonneg.2 hneg)]
      have hx' : x ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (N : ℝ) := hxhi
      linarith
    obtain ⟨n, hn2, hnN, hL, hR⟩ := cell_index (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) N hN2 x hlob.le hxN
    have hnr : (n : ℝ) ≤ N := by exact_mod_cast hnN
    have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hT := ht c hct ⟨hE1, hCe, hlow⟩ n x hn2 hnN (hxs n hn2 (by omega)) hL hR
    have hs := hσ c hcσ n hn2 (by linarith) x hL hR
    -- σ̂ x ≥ 0
    have hy1 := hchi ((n : ℝ) - 1 / 2) (by linarith) (by linarith)
    have hSpos : 0 < SfunOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) - 1 / 2) := by
      have hac : (n : ℝ) - 1 / 2 ≤ kTip / 4 * c := by
        have := mul_le_mul_of_nonneg_right hν hc0.le
        nlinarith only [hnr, hNle, this, hc0, hk]
      have := (hSr c hcR ((n : ℝ) - 1 / 2) (by linarith) hac).1
      linarith
    have hsg : 0 ≤ sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x := by
      have h := (hsig c hcs (chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) - 1 / 2))
        ⟨by linarith [hy1.1, hρs], by linarith [hy1.2.1]⟩ x ⟨by linarith [hy1.1, hρs, hL], by linarith [hy1.1, hL, hR, (hchi ((n : ℝ) + 1 / 2) (by linarith) (by linarith)).2.1]⟩).1 hL
      have e : sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) - 1 / 2)) =
          SfunOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) - 1 / 2) / lam c := by
        unfold sigmaHatOf; rw [hy1.2.2]
      rw [e] at h
      exact le_trans (div_nonneg hSpos.le hl0.le) h
    have hpc := pow_conv (n := n) (s := sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) (Cσ := Cσ) (by linarith) hCσ hsg hs
    rw [abs_of_nonneg hsg]
    set q := (1 + sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) ^ (-(1 / 2) : ℝ) with hq
    have hq0 : 0 ≤ q := Real.rpow_nonneg (by linarith) _
    have h1 : lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ (1 + Cσ) ^ (1 / 2 : ℝ) * (lam c * q) := by
      have := mul_le_mul_of_nonneg_left hpc hl0.le
      nlinarith only [this]
    have hlq : 0 ≤ lam c * q := by positivity
    calc _ ≤ Ct * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹) := hT
      _ ≤ Ct * ((1 + Cσ) ^ (1 / 2 : ℝ) * (lam c * q) + c⁻¹) := mul_le_mul_of_nonneg_left (by linarith) hCt
      _ ≤ _ := by
        nlinarith only [mul_nonneg hCb hlq, mul_nonneg hCb hr0, mul_nonneg (mul_nonneg hCt hp0) hlq,
          mul_nonneg hCt hlq, mul_nonneg hCt hr0, mul_nonneg (mul_nonneg hCt hp0) hr0]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_sum_windowOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_sum_windowOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
