module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiStarInst

/-!
# FIVE-U package E7, part 29: the per-site data on all sites `2 ≤ k ≤ 2N` (E7.7i)

`xiDet_site_data` is the per-site data of `xiDet_xiStar_inst` (`χ̃_k ∈ [ξ_*, ξ_*+1]`, the gap `χ̃_k - ξ_* ≥ λ k^{2/3}/L`,
`0 < ε'_k ≤ 1/8`, `ε'_k² ≤ E λ³`, `ε̃_k² ≤ B² ε'_k²`) extracted for every `2 ≤ k ≤ 2 N_split` (the sites of the window splitting),
together with `λ ≤ 1`.  Class: proved.
-/

@[expose] public section

open Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.ModularBootstrap.Upper.Comb

theorem xiDet_site_data (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) {Ce : ℝ} :
    ∃ E B Lc c1 : ℝ, 0 ≤ E ∧ 0 ≤ B ∧ 0 < Lc ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < coshm1 P c k ∧ eta P c k < 1 / 4 ∧ 0 ≤ epsPrime P c k ∧ epsPrime P c k ≤ 1 / 8) →
      (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
        eta P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → eta P c k ^ 2 ≤ lam c) →
      lam c ≤ 1 ∧ ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
        chiTilde P.toCutoffParams c (k : ℝ) ∈ Set.Icc xiStar (xiStar + 1) ∧
        lam c * (k : ℝ) ^ (2 / 3 : ℝ) / Lc ≤ chiTilde P.toCutoffParams c (k : ℝ) - xiStar ∧
        0 < epsPrime P c k ∧ epsPrime P c k ≤ 1 / 8 ∧ epsPrime P c k ^ 2 ≤ E * lam c ^ 3 ∧
        epsTil P c k ^ 2 ≤ B ^ 2 * epsPrime P c k ^ 2 := by
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  obtain ⟨B, Kw, hB, hKw, c1T, hc1T, hT⟩ := tilde_derivs P.toCutoffParams hν
  obtain ⟨K, hK, c1x, hc1x, hsz⟩ := chiSh_sizes P.toCutoffParams
  obtain ⟨c1R, hc1R, hR⟩ := S_range P.toCutoffParams
  obtain ⟨B0, c1h, hB0, hc1h, hchart⟩ := UpperE6.tauHat_tip_chart P.toCutoffParams
  obtain ⟨c1L, hc1L, hL⟩ := lam_mul_large (200 * B0)
  obtain ⟨c1l, hc1l, hl1⟩ := lam_le_of_large (ε := 1) one_pos
  obtain ⟨Ke, c1e, hKe, hc1e, hepsq⟩ := UpperE6.epsPrime_sq_le P.toCutoffParams
  have hCl := c1K0_pos
  set M : ℝ := max Ce 1 with hM
  have hM0 : 0 ≤ M := le_trans zero_le_one (le_max_right _ _)
  have hM1 : 1 ≤ M := le_max_right _ _
  set Lc : ℝ := 200 * (1 + c1K0) with hLc
  have hLc0 : 0 < Lc := by positivity
  have hcc : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → (c1T ≤ c ∧ c1x ≤ c ∧ c1R ≤ c ∧ c1h ≤ c ∧ c1L ≤ c ∧ c1l ≤ c ∧ c1e ≤ c ∧
      2 ≤ c ∧ 7 / kTip ≤ c ∧ 2 / P.ν0 ≤ c) := by
    refine ⟨max 2 (max (max (max c1T c1x) (max c1R c1h)) (max (max c1L c1l) (max c1e (max (7 / kTip) (2 / P.ν0))))),
      le_trans (by norm_num) (le_max_left _ _), fun c hc => ?_⟩
    simp only [max_le_iff] at hc
    obtain ⟨hc2, ⟨⟨hcT, hcx⟩, hcR, hch⟩, ⟨hcL, hcl⟩, hce, hc7, hcν⟩ := hc
    exact ⟨hcT, hcx, hcR, hch, hcL, hcl, hce, hc2, hc7, hcν⟩
  obtain ⟨c1, hc1, hcc⟩ := hcc
  refine ⟨Ke ^ 2 * M, B, Lc, c1, by positivity, by linarith, hLc0, hc1, fun c hc hE hCe' hlow => ?_⟩
  obtain ⟨hcT, hcx, hcR, hch, hcL, hcl, hce, hc2, hc7, hcν⟩ := hcc c hc
  have hc0 : 0 < c := by linarith
  have hlam0 : 0 < lam c := UpperE7.lam_pos7 hc0
  have hl1' := hl1 c hcl
  have hLc' := hL c hcL
  set N := Nsplit P.toCutoffParams c with hN
  have hNle : (N : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hkN : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * N → (1 : ℝ) ≤ k ∧ (k : ℝ) ≤ 2 * N ∧ (k : ℝ) ≤ kTip / 4 * c := by
    intro k hk2 hkN
    have h1 : (k : ℝ) ≤ 2 * N := by exact_mod_cast hkN
    have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    refine ⟨by linarith, h1, ?_⟩
    have := mul_le_mul_of_nonneg_right hν hc0.le
    nlinarith only [h1, hNle, this, hc0, hk]
  refine ⟨hl1', fun k hk2 hkN' => ?_⟩
  obtain ⟨hk1, hk2N, hk4⟩ := hkN k hk2 hkN'
  have hkpos : (0 : ℝ) < k := by linarith
  have hu : 1 ≤ (k : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
  obtain ⟨hcoshm, -, he0', he8⟩ := hE k hk2
  obtain ⟨t1, t2, t3, hCh, hbd, hk'⟩ := hT c hcT
  obtain ⟨hy0, hy1, hτS, -⟩ := hk' (k : ℝ) hk1 hk2N
  set y := chiTilde P.toCutoffParams c (k : ℝ) with hy
  have hyK : 0 < Kw / c := by positivity
  have hyi : y ∈ Set.Icc xiStar (xiStar + 1) := ⟨by linarith, hy1⟩
  -- eps' > 0
  have hxj : 0 < xj1 P.toCutoffParams c (k : ℝ) := by
    obtain ⟨-, -, -, -, -, h, -⟩ := hsz c hcx (k : ℝ) hk1 hk4
    exact h
  have hep : epsPrime P c k = eta P c k * xj1 P.toCutoffParams c (k : ℝ) := by
    unfold epsPrime xj1; rw [div_eq_mul_inv]
  have hepos : 0 < epsPrime P c k := by rw [hep]; exact mul_pos (eta_pos7 P c k hcoshm) hxj
  -- eta^2 bound
  have hη : eta P c k ^ 2 ≤ M * lam c * (k : ℝ) ^ (2 / 3 : ℝ) := by
    by_cases hk : P.n0 < k
    · have := hCe' k hk hkN'
      refine this.trans ?_
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Ce 1) hlam0.le)
        (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (2 / 3 : ℝ))
      exact this
    · push Not at hk
      refine (hlow k hk2 hk).trans ?_
      have h := mul_le_mul hM1 hu zero_le_one hM0
      nlinarith only [h, hlam0]
  have hε2 := hepsq P rfl c hce k (by omega) hk4 M hM0 hη
  -- derivative bound
  have hder : deriv (tauHat P.toCutoffParams c) y = t1 y := (hCh y (by linarith)).1.deriv
  have ht1 : |t1 y| ≤ B := (hbd y (by linarith) hy1).2.1
  have hεt : epsTil P c k ^ 2 ≤ B ^ 2 * epsPrime P c k ^ 2 := by
    rw [epsTil_eq P hc0 k, hder, mul_pow]
    have : t1 y ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht1 2
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  -- gap
  have hS := (hR c hcR (k : ℝ) hk1 hk4)
  have hS3 : epsA c (k : ℝ) / 100 ≤ Sfun P.toCutoffParams c (k : ℝ) := hS.2.2.1
  obtain ⟨T1, T2, hch⟩ := hchart c hch
  have hdiff := (abs_le.1 (hch y (by linarith) hy1).2.2.2.2).2
  have hlin := langerTau_le_lin (x := y) (by linarith) (by linarith)
  have hBc : B0 * c⁻¹ ≤ lam c / 200 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hc0]; nlinarith only [hLc']
  have hepsA : epsA c (k : ℝ) = lam c * (k : ℝ) ^ (2 / 3 : ℝ) := rfl
  have hgap : lam c * (k : ℝ) ^ (2 / 3 : ℝ) / Lc ≤ y - xiStar := by
    rw [div_le_iff₀ hLc0]
    rw [hepsA] at hS3
    have h1 : tauHat P.toCutoffParams c y = Sfun P.toCutoffParams c (k : ℝ) := hτS
    have h2 : lam c * (k : ℝ) ^ (2 / 3 : ℝ) ≤ 200 * ((1 + c1K0) * (y - xiStar)) := by
      nlinarith only [hS3, h1, hdiff, hlin, hBc, hlam0, hu]
    nlinarith only [h2, hLc]
  exact ⟨hyi, hgap, hepos, he8, hε2, hεt⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_site_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_site_data

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem xiDet_site_dataOf (D : UpperDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) {Ce : ℝ} :
    ∃ E B Lc c1 : ℝ, 0 ≤ E ∧ 0 ≤ B ∧ 0 < Lc ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < coshm1Of D P c k ∧ etaOf D P c k < 1 / 4 ∧ 0 ≤ epsPrimeOf D P c k ∧ epsPrimeOf D P c k ≤ 1 / 8) →
      (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
        etaOf D P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → etaOf D P c k ^ 2 ≤ lam c) →
      lam c ≤ 1 ∧ ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
        chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∈ Set.Icc xiStar (xiStar + 1) ∧
        lam c * (k : ℝ) ^ (2 / 3 : ℝ) / Lc ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) - xiStar ∧
        0 < epsPrimeOf D P c k ∧ epsPrimeOf D P c k ≤ 1 / 8 ∧ epsPrimeOf D P c k ^ 2 ≤ E * lam c ^ 3 ∧
        epsTilOf D P c k ^ 2 ≤ B ^ 2 * epsPrimeOf D P c k ^ 2 := by
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  obtain ⟨B, Kw, hB, hKw, c1T, hc1T, hT⟩ := tilde_derivsOf D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨K, hK, c1x, hc1x, hsz⟩ := chiShOf_sizes D.toOuterStripDatum P.toCutoffParams
  obtain ⟨c1R, hc1R, hR⟩ := S_rangeOf D.toOuterTipDatum P.toCutoffParams
  obtain ⟨B0, c1h, hB0, hc1h, hchart⟩ := UpperE6.tauHatOf_tip_chart D.toOuterTipDatum P.toCutoffParams
  obtain ⟨c1L, hc1L, hL⟩ := lam_mul_large (200 * B0)
  obtain ⟨c1l, hc1l, hl1⟩ := lam_le_of_large (ε := 1) one_pos
  obtain ⟨Ke, c1e, hKe, hc1e, hepsq⟩ := UpperE6.epsPrimeOf_sq_le D P.toCutoffParams
  have hCl := c1K0_pos
  set M : ℝ := max Ce 1 with hM
  have hM0 : 0 ≤ M := le_trans zero_le_one (le_max_right _ _)
  have hM1 : 1 ≤ M := le_max_right _ _
  set Lc : ℝ := 200 * (1 + c1K0) with hLc
  have hLc0 : 0 < Lc := by positivity
  have hcc : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → (c1T ≤ c ∧ c1x ≤ c ∧ c1R ≤ c ∧ c1h ≤ c ∧ c1L ≤ c ∧ c1l ≤ c ∧ c1e ≤ c ∧
      2 ≤ c ∧ 7 / kTip ≤ c ∧ 2 / P.ν0 ≤ c) := by
    refine ⟨max 2 (max (max (max c1T c1x) (max c1R c1h)) (max (max c1L c1l) (max c1e (max (7 / kTip) (2 / P.ν0))))),
      le_trans (by norm_num) (le_max_left _ _), fun c hc => ?_⟩
    simp only [max_le_iff] at hc
    obtain ⟨hc2, ⟨⟨hcT, hcx⟩, hcR, hch⟩, ⟨hcL, hcl⟩, hce, hc7, hcν⟩ := hc
    exact ⟨hcT, hcx, hcR, hch, hcL, hcl, hce, hc2, hc7, hcν⟩
  obtain ⟨c1, hc1, hcc⟩ := hcc
  refine ⟨Ke ^ 2 * M, B, Lc, c1, by positivity, by linarith, hLc0, hc1, fun c hc hE hCe' hlow => ?_⟩
  obtain ⟨hcT, hcx, hcR, hch, hcL, hcl, hce, hc2, hc7, hcν⟩ := hcc c hc
  have hc0 : 0 < c := by linarith
  have hlam0 : 0 < lam c := UpperE7.lam_pos7 hc0
  have hl1' := hl1 c hcl
  have hLc' := hL c hcL
  set N := Nsplit P.toCutoffParams c with hN
  have hNle : (N : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hkN : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * N → (1 : ℝ) ≤ k ∧ (k : ℝ) ≤ 2 * N ∧ (k : ℝ) ≤ kTip / 4 * c := by
    intro k hk2 hkN
    have h1 : (k : ℝ) ≤ 2 * N := by exact_mod_cast hkN
    have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    refine ⟨by linarith, h1, ?_⟩
    have := mul_le_mul_of_nonneg_right hν hc0.le
    nlinarith only [h1, hNle, this, hc0, hk]
  refine ⟨hl1', fun k hk2 hkN' => ?_⟩
  obtain ⟨hk1, hk2N, hk4⟩ := hkN k hk2 hkN'
  have hkpos : (0 : ℝ) < k := by linarith
  have hu : 1 ≤ (k : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
  obtain ⟨hcoshm, -, he0', he8⟩ := hE k hk2
  obtain ⟨t1, t2, t3, hCh, hbd, hk'⟩ := hT c hcT
  obtain ⟨hy0, hy1, hτS, -⟩ := hk' (k : ℝ) hk1 hk2N
  set y := chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) with hy
  have hyK : 0 < Kw / c := by positivity
  have hyi : y ∈ Set.Icc xiStar (xiStar + 1) := ⟨by linarith, hy1⟩
  -- eps' > 0
  have hxj : 0 < xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) := by
    obtain ⟨-, -, -, -, -, h, -⟩ := hsz c hcx (k : ℝ) hk1 hk4
    exact h
  have hep : epsPrimeOf D P c k = etaOf D P c k * xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) := by
    unfold epsPrimeOf xj1Of; rw [div_eq_mul_inv]
  have hepos : 0 < epsPrimeOf D P c k := by rw [hep]; exact mul_pos (eta_pos7Of D P c k hcoshm) hxj
  -- eta^2 bound
  have hη : etaOf D P c k ^ 2 ≤ M * lam c * (k : ℝ) ^ (2 / 3 : ℝ) := by
    by_cases hk : P.n0 < k
    · have := hCe' k hk hkN'
      refine this.trans ?_
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Ce 1) hlam0.le)
        (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (2 / 3 : ℝ))
      exact this
    · push Not at hk
      refine (hlow k hk2 hk).trans ?_
      have h := mul_le_mul hM1 hu zero_le_one hM0
      nlinarith only [h, hlam0]
  have hε2 := hepsq P rfl c hce k (by omega) hk4 M hM0 hη
  -- derivative bound
  have hder : deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) y = t1 y := (hCh y (by linarith)).1.deriv
  have ht1 : |t1 y| ≤ B := (hbd y (by linarith) hy1).2.1
  have hεt : epsTilOf D P c k ^ 2 ≤ B ^ 2 * epsPrimeOf D P c k ^ 2 := by
    rw [epsTil_eqOf D P hc0 k, hder, mul_pow]
    have : t1 y ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht1 2
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  -- gap
  have hS := (hR c hcR (k : ℝ) hk1 hk4)
  have hS3 : epsA c (k : ℝ) / 100 ≤ SfunOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) := hS.2.2.1
  obtain ⟨T1, T2, hch⟩ := hchart c hch
  have hdiff := (abs_le.1 (hch y (by linarith) hy1).2.2.2.2).2
  have hlin := langerTau_le_lin (x := y) (by linarith) (by linarith)
  have hBc : B0 * c⁻¹ ≤ lam c / 200 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hc0]; nlinarith only [hLc']
  have hepsA : epsA c (k : ℝ) = lam c * (k : ℝ) ^ (2 / 3 : ℝ) := rfl
  have hgap : lam c * (k : ℝ) ^ (2 / 3 : ℝ) / Lc ≤ y - xiStar := by
    rw [div_le_iff₀ hLc0]
    rw [hepsA] at hS3
    have h1 : tauHatOf D.toOuterTipDatum P.toCutoffParams c y = SfunOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) := hτS
    have h2 : lam c * (k : ℝ) ^ (2 / 3 : ℝ) ≤ 200 * ((1 + c1K0) * (y - xiStar)) := by
      nlinarith only [hS3, h1, hdiff, hlin, hBc, hlam0, hu]
    nlinarith only [h2, hLc]
  exact ⟨hyi, hgap, hepos, he8, hε2, hεt⟩


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_site_dataOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_site_dataOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
