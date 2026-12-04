module

public import Mathlib
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7CellPair
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7CellRatio
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7NearSiteB
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiFar
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7DriftRem

/-!
# FIVE-U package E7, part 51: the refined cell weight (step (c))

`eps_le_spacing_ref`: the width-to-spacing ratio with the true size of the E1 height clause,
`ε̂_n² ≤ W λ n^{2/3} s'(n)²` (`W = max(C_e,1)(K L)²`), instead of the constant weight `W_b` of `eps_le_spacing`.
`driftRem_sum_ref`: the drift remainder over `m ≤ M` is `≤ C λ³ M` (not `C/c`).
`xiDet_cell_pair_ref`: the paired sum of one cell is `≤ C (λ² n^{1/3} + λ n^{-1/3} c⁻¹ (1+log c)²)`, the TeX's
`λ s'(n) W̄ = O(λ² n^{1/3})` plus the (exponentially smaller) interpolation mismatch.  Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.FiveTerm.UpperE6

theorem eps_le_spacing_ref (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) (Ce : ℝ) : ∃ Wb c1 : ℝ, 0 ≤ Wb ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < coshm1 P c k ∧ eta P c k < 1 / 4 ∧ 0 ≤ epsPrime P c k ∧ epsPrime P c k ≤ 1 / 8) →
      (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
        eta P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → eta P c k ^ 2 ≤ lam c) →
      ∀ (s s1 s2 s3 : ℝ → ℝ) (C0 : ℝ), ScaleHyp s s1 s2 s3 C0 →
      (∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) →
        s a = sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c a)) →
      ∀ n : ℕ, 2 ≤ n → n + 1 ≤ 2 * Nsplit P.toCutoffParams c →
        epsHat P c n ^ 2 ≤ Wb * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) * s1 n ^ 2 := by
  obtain ⟨c1a, hc1a, ha⟩ := s1_eq_of_chart P.toCutoffParams hν
  obtain ⟨L, U, c1d, hL, hU, hc1d, hd⟩ := chiTilde_deriv_two_sided P.toCutoffParams hν
  obtain ⟨K, hK, c1x, hc1x, hsz⟩ := chiSh_sizes P.toCutoffParams
  obtain ⟨C0', c1s, hc1s, hs'⟩ := chiTilde_scaleHyp P.toCutoffParams hν
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  refine ⟨max Ce 1 * (K * L) ^ 2, max (max (max c1a c1d) (max c1x c1s)) (2 / P.ν0), by positivity, ?_, fun c hc hE hCe hlow s s1 s2 s3 C0 hs hsig n hn hnN => ?_⟩
  · have := le_max_left c1a c1d
    have := le_max_left (max c1a c1d) (max c1x c1s)
    linarith [le_max_left (max (max c1a c1d) (max c1x c1s)) (2 / P.ν0), hc1a]
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hca, hcd⟩, hcx, hcs⟩, hcν⟩ := hc
  have hc0 : 0 < c := by linarith [hc1a]
  have hl := lam_pos7 hc0
  obtain ⟨hs1, hD⟩ := ha c hca s s1 s2 s3 C0 hs hsig n hn hnN
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnN' : (n : ℝ) + 1 ≤ 2 * Nsplit P.toCutoffParams c := by exact_mod_cast hnN
  obtain ⟨hcoshm, hη4, he0, he8⟩ := hE n hn
  have hη0 : 0 ≤ eta P c n := UpperE6.eta_nonneg P c n
  have hep : epsPrime P c n = eta P c n * xj1 P.toCutoffParams c (n : ℝ) := by
    unfold epsPrime xj1; rw [div_eq_mul_inv]
  -- n ≤ kTip/4 c
  have hNle : (Nsplit P.toCutoffParams c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hn4 : (n : ℝ) ≤ kTip / 4 * c := by
    have := mul_le_mul_of_nonneg_right hν hc0.le
    nlinarith only [hnN', hNle, this, hc0, hk]
  obtain ⟨-, -, -, -, -, hx0, -, hxK, -, -⟩ := hsz c hcx (n : ℝ) (by linarith) hn4
  obtain ⟨h0, -⟩ := hd c hcd (n : ℝ) (by linarith) (by linarith)
  have hc'0 : 0 ≤ deriv (chiTilde P.toCutoffParams c) n := ((hs' c hcs).pos n (by linarith)).le
  have hxj : xj1 P.toCutoffParams c (n : ℝ) ≤ K * L * deriv (chiTilde P.toCutoffParams c) n := by
    have h1 : (n : ℝ) * xj1 P.toCutoffParams c (n : ℝ) ≤ K * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) := hxK
    have h2 : K * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) ≤ K * (L * ((n : ℝ) * deriv (chiTilde P.toCutoffParams c) n)) :=
      mul_le_mul_of_nonneg_left h0 (by linarith)
    have h3 : (n : ℝ) * xj1 P.toCutoffParams c (n : ℝ) ≤ (n : ℝ) * (K * L * deriv (chiTilde P.toCutoffParams c) n) := by
      nlinarith only [h1, h2]
    exact le_of_mul_le_mul_left h3 hn0
  have hηsq : eta P c n ^ 2 ≤ max Ce 1 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) := by
    have hu : 1 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hlu : 0 ≤ lam c * (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
    by_cases hn0' : P.n0 < n
    · have := hCe n hn0' (by omega)
      calc eta P c n ^ 2 ≤ Ce * lam c * (n : ℝ) ^ (2 / 3 : ℝ) := this
        _ = Ce * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hlu
    · have := hlow n hn (by omega)
      calc eta P c n ^ 2 ≤ lam c := this
        _ = 1 * lam c := by ring
        _ ≤ 1 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hlu
  have hε : epsPrime P c n ^ 2 ≤ max Ce 1 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) * ((K * L) ^ 2 * deriv (chiTilde P.toCutoffParams c) n ^ 2) := by
    rw [hep, mul_pow]
    have h2 : xj1 P.toCutoffParams c (n : ℝ) ^ 2 ≤ (K * L * deriv (chiTilde P.toCutoffParams c) n) ^ 2 :=
      pow_le_pow_left₀ hx0.le hxj 2
    calc eta P c n ^ 2 * xj1 P.toCutoffParams c (n : ℝ) ^ 2 ≤
        (max Ce 1 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ))) * (K * L * deriv (chiTilde P.toCutoffParams c) n) ^ 2 :=
          mul_le_mul hηsq h2 (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hε0 : 0 ≤ epsPrime P c n := he0
  have hεt := epsTil_eq P hc0 n
  have hεhat : epsHat P c n = deriv (tauHat P.toCutoffParams c) (chiTilde P.toCutoffParams c n) * epsPrime P c n / lam c := by
    have : lam c * epsHat P c n = epsTil P c n := rfl
    rw [hεt] at this
    field_simp
    linarith
  rw [hεhat, hs1]
  set D := deriv (tauHat P.toCutoffParams c) (chiTilde P.toCutoffParams c n)
  have hD0 : 0 < D := by linarith
  have e1 : (D * epsPrime P c n / lam c) ^ 2 = (D / lam c) ^ 2 * epsPrime P c n ^ 2 := by ring
  have e2 : (D * deriv (chiTilde P.toCutoffParams c) n / lam c) ^ 2 =
      (D / lam c) ^ 2 * deriv (chiTilde P.toCutoffParams c) n ^ 2 := by ring
  rw [e1, e2]
  calc (D / lam c) ^ 2 * epsPrime P c n ^ 2 ≤ (D / lam c) ^ 2 * (max Ce 1 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) *
        ((K * L) ^ 2 * deriv (chiTilde P.toCutoffParams c) n ^ 2)) :=
        mul_le_mul_of_nonneg_left hε (by positivity)
    _ = _ := by ring

lemma lam_rpow_le_one {c n : ℝ} (hc0 : 0 < c) (hn0 : 0 < n) (hnk : n ≤ kTip * c / 10) :
    lam c * n ^ (2 / 3 : ℝ) ≤ 1 := by
  obtain ⟨q, hq, hq3, -, hq2, -⟩ := rpow_cube_data hn0
  rw [hq2]
  refine nearB_cube_le (lam_pos7 hc0).le hq3 ?_
  have hk := kTip_pos
  have hl3 : lam c ^ 3 = 1 / ((kTip * c) ^ 2) := by
    rw [eq_div_iff (by positivity)]; linarith [UpperE6.lam_cube hc0]
  rw [hl3, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
  have : n ^ 2 ≤ (kTip * c / 10) ^ 2 := pow_le_pow_left₀ hn0.le hnk 2
  nlinarith [sq_nonneg (kTip * c)]

theorem driftRem_sum_ref (P : UpperParams) (E B : ℝ) (hE : 0 ≤ E) (hB : 0 ≤ B) :
    ∃ ρ C c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ (n M : ℕ) (x : ℝ),
      x ∈ Icc (xiStar - ρ) (xiStar + 1) →
      (∀ m ∈ Finset.Icc 1 M, ∀ j : ℕ, (j = n + m ∨ j = n - m) →
        chiTilde P.toCutoffParams c (j : ℝ) ∈ Icc xiStar (xiStar + 1) ∧ x ≠ chiTilde P.toCutoffParams c (j : ℝ) ∧
        0 < epsPrime P c j ∧ epsPrime P c j ≤ 1 / 8 ∧ epsPrime P c j ^ 2 ≤ E * lam c ^ 3 ∧
        epsTil P c j ^ 2 ≤ B ^ 2 * epsPrime P c j ^ 2) →
      ∑ m ∈ Finset.Icc 1 M, (|driftRem P c (n + m) x| + |driftRem P c (n - m) x|) ≤
        C * (lam c ^ 3 * M) := by
  obtain ⟨ρ, A1, A2, c1, hρ, hρξ, hA1, hA2, hc1, h⟩ := driftRem_le P
  refine ⟨ρ, 2 * ((A1 + A2 * B ^ 2) * E), c1, hρ, hρξ, by positivity, hc1, fun c hc n M x hx hdat => ?_⟩
  have hsite : ∀ m ∈ Finset.Icc 1 M, ∀ j : ℕ, (j = n + m ∨ j = n - m) →
      |driftRem P c j x| ≤ (A1 + A2 * B ^ 2) * E * lam c ^ 3 := by
    intro m hm j hj
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hdat m hm j hj
    refine (h c hc hx h1 h2 h3 h4).trans ?_
    calc A1 * epsPrime P c j ^ 2 + A2 * epsTil P c j ^ 2 ≤ A1 * (E * lam c ^ 3) + A2 * (B ^ 2 * (E * lam c ^ 3)) := by
          apply add_le_add (mul_le_mul_of_nonneg_left h5 hA1)
          exact mul_le_mul_of_nonneg_left (h6.trans (mul_le_mul_of_nonneg_left h5 (sq_nonneg B))) hA2
      _ = _ := by ring
  have hterm : ∀ m ∈ Finset.Icc 1 M, |driftRem P c (n + m) x| + |driftRem P c (n - m) x| ≤
      2 * ((A1 + A2 * B ^ 2) * E * lam c ^ 3) := fun m hm =>
    by have := hsite m hm (n + m) (Or.inl rfl); have := hsite m hm (n - m) (Or.inr rfl); linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  refine le_of_eq ?_
  ring

lemma J_decay {c ν : ℝ} {N M : ℕ} (hν : 0 < ν) (hc : 1 ≤ c) (hN : ν * c / 2 ≤ (N : ℝ)) (hM : 1 ≤ M)
    (hMc : (M : ℝ) ≤ c) :
    (c⁻¹ * Real.log c + 1 / (N : ℝ) ^ 2) * (1 + Real.log M) ≤ max 1 (4 / ν ^ 2) * (c⁻¹ * (1 + Real.log c) ^ 2) := by
  have hc0 : 0 < c := by linarith
  have hlc : 0 ≤ Real.log c := Real.log_nonneg hc
  have hlM : Real.log M ≤ Real.log c := Real.log_le_log (by exact_mod_cast hM) hMc
  have hlM0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have hNp : 0 < (N : ℝ) := lt_of_lt_of_le (by positivity) hN
  have hN2 : 1 / (N : ℝ) ^ 2 ≤ (4 / ν ^ 2) * c⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (ν * c / 2) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hN 2
    have e : (4 / ν ^ 2 * c⁻¹) * (ν * c / 2) ^ 2 = c := by field_simp; norm_num
    calc 1 = 1 := rfl
      _ ≤ (4 / ν ^ 2 * c⁻¹) * (ν * c / 2) ^ 2 := by rw [e]; exact hc
      _ ≤ _ := by gcongr
  set K := max 1 (4 / ν ^ 2) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK2 : 4 / ν ^ 2 ≤ K := le_max_right _ _
  have h1 : (c⁻¹ * Real.log c + 1 / (N : ℝ) ^ 2) ≤ c⁻¹ * (Real.log c + K) := by
    have : (4 / ν ^ 2) * c⁻¹ ≤ K * c⁻¹ := mul_le_mul_of_nonneg_right hK2 (by positivity)
    nlinarith
  calc (c⁻¹ * Real.log c + 1 / (N : ℝ) ^ 2) * (1 + Real.log M) ≤ (c⁻¹ * (Real.log c + K)) * (1 + Real.log c) :=
        mul_le_mul h1 (by linarith) (by linarith) (by positivity)
    _ ≤ (c⁻¹ * (K * (1 + Real.log c))) * (1 + Real.log c) := by
        gcongr; nlinarith
    _ = _ := by ring

theorem xiDet_cell_pair_ref : ∃ νs : ℝ, 0 < νs ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs → Km P.ν0 ≤ P.Kδ →
    2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce : ℝ, ∃ (C : ℝ) (n1 : ℕ) (c1 : ℝ), 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < coshm1 P c k ∧ eta P c k < 1 / 4 ∧ 0 ≤ epsPrime P c k ∧ epsPrime P c k ≤ 1 / 8) →
      (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
        eta P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → eta P c k ^ 2 ≤ lam c) →
      ∀ (n : ℕ) (x : ℝ), n1 ≤ n → n ≤ Nsplit P.toCutoffParams c →
        chiTilde P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTilde P.toCutoffParams c ((n : ℝ) + 1 / 2) →
      |∑ m ∈ Finset.Icc 1 (n / 4), (XiDet P c (n + m) x + XiDet P c (n - m) x)| ≤
        C * (lam c ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) +
          lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) * (c⁻¹ * (1 + Real.log c) ^ 2)) := by
  obtain ⟨a0, ha0, νs0, hνs0, Km, hI⟩ := e7_interp
  have hk := kTip_pos
  refine ⟨min νs0 (kTip / 10), lt_min hνs0 (by positivity), Km, fun P hνs hK hCI Ce => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hνs.trans (min_le_right _ _)
  have hν0 := P.ν0_pos
  obtain ⟨C0, hC0, hP⟩ := hI P.toCutoffParams (hνs.trans (min_le_left _ _))
  obtain ⟨Cθ, c1I, hCθ, hc1I, hcI⟩ := hP P rfl hK hCI
  clear hI hP
  obtain ⟨ρg, Mg, c1g, hρg, hρgξ, hMg, hc1g, hgam⟩ := gamma_sites P.toCutoffParams hν
  obtain ⟨Wb, c1w, hWb, hc1w, hwb⟩ := eps_le_spacing_ref P hν Ce
  obtain ⟨Bs, c1b, hBs, hc1b, hb⟩ := scale_s1_le P.toCutoffParams hν
  obtain ⟨E, B, Lc, c1sd, hE, hB, hLc, hc1sd, hsd⟩ := xiDet_site_data P hν (Ce := Ce)
  obtain ⟨ρd, Cd, c1d, hρd, hρdξ, hCd, hc1d, hdr⟩ := driftRem_sum_ref P E B hE hB
  obtain ⟨ρs, c1s, hρs, hρsξ, hc1s, hsig⟩ := sigmaHat_le_iff P.toCutoffParams
  obtain ⟨c1t, hc1t, htau⟩ := tauHat_sub_ne P.toCutoffParams
  obtain ⟨c1l, hc1l, hgapne⟩ := cell_site_ne P.toCutoffParams hν
  obtain ⟨Bt, Kw, hBt, hKw, c1T, hc1T, htd⟩ := tilde_derivs P.toCutoffParams hν
  set C0' : ℝ := max C0 Mg with hC0'
  have hC0'0 : 0 ≤ C0' := hC0.trans (le_max_left _ _)
  set c0 : ℝ := max Wb 1 with hc0def
  obtain ⟨C1, n1a, hC1, hpair⟩ := xiDet_pair_sum_w (C0 := C0') (c0 := c0) hC0'0 (le_max_right _ _)
  set Jc' : ℝ := Cθ * Real.exp (2 * C0') with hJc'
  have hJc'0 : 0 ≤ Jc' := by positivity
  refine ⟨C1 * Bs * Wb + Cd + C1 * Bs * Jc' * max 1 (4 / P.ν0 ^ 2), max ⌈n1a⌉₊ (max (2 * P.n0 + 2) (max ⌈4 * a0⌉₊ 16)),
    max c1I (max c1g (max c1w (max c1b (max c1sd (max c1d (max c1s (max c1t (max c1l (max c1T (2 / P.ν0)))))))))),
    by positivity, ?_, fun c hc hE1 hCe hlow n x hn1 hnN hxL hxR => ?_⟩
  · have := le_max_left c1I (max c1g (max c1w (max c1b (max c1sd (max c1d (max c1s (max c1t (max c1l (max c1T (2 / P.ν0))))))))))
    linarith
  simp only [max_le_iff] at hc hn1
  obtain ⟨hcI', hcg, hcw, hcb, hcsd, hcd, hcs, hct, hcl, hcT, hcν⟩ := hc
  obtain ⟨hn1a, hn1b, hn1c, hn1d⟩ := hn1
  have hc1 : 1 ≤ c := hc1I.trans hcI'
  have hc0 : 0 < c := by linarith
  have hlam := lam_pos7 hc0
  set N := Nsplit P.toCutoffParams c with hN
  have hNge := nsplit_ge P.toCutoffParams hcν
  have hNle : (N : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hNc : (N : ℝ) ≤ c := by
    have : P.ν0 * c ≤ 1 * c := mul_le_mul_of_nonneg_right P.ν0_lt_one.le hc0.le
    linarith
  have hN1 : (1 : ℝ) ≤ N := hNge.1
  have hnr : n1a ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn1a)
  have h4a : 4 * a0 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn1c)
  have hn16 : 16 ≤ n := hn1d
  have hn2 : (2 : ℝ) ≤ n := by have : (2 : ℕ) ≤ n := by omega
                               exact_mod_cast this
  have hn0r : (0 : ℝ) < n := by linarith
  set M := n / 4 with hM
  have hM1 : 1 ≤ M := by omega
  have h4M : 4 * M ≤ n := by omega
  have hMr : 4 * (M : ℝ) ≤ n := by exact_mod_cast h4M
  have hMn : 2 * (M : ℝ) ≤ n := by linarith [(by exact_mod_cast hM1 : (1 : ℝ) ≤ M)]
  have hnNr : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hMN : M ≤ N := by omega
  have hnN2 : n + 1 ≤ 2 * N := by omega
  have hnN2r : (n : ℝ) + 1 ≤ 2 * N := by exact_mod_cast hnN2
  -- the interpolated curves
  obtain ⟨s, s1, s2, s3, w, w1, w2, hS, hs, hW, hwe, hwb'⟩ := hcI c hcI'
  have hS' := scaleHyp_enlarge hS (le_max_left C0 Mg)
  have hW' := weightHyp_enlarge hW (le_max_left C0 Mg)
  -- real-index chart facts
  obtain ⟨t1, t2, t3, hCh, hbd, hk'⟩ := htd c hcT
  have hKc : 0 < Kw / c := by positivity
  have hchi : ∀ a : ℝ, 1 ≤ a → a ≤ 2 * N →
      xiStar < chiTilde P.toCutoffParams c a ∧ chiTilde P.toCutoffParams c a ≤ xiStar + 1 := fun a h1 h2 => by
    obtain ⟨h, h', -, -⟩ := hk' a h1 h2
    exact ⟨by linarith, h'⟩
  obtain ⟨hcL1, hcL2⟩ := hchi ((n : ℝ) - 1 / 2) (by linarith) (by linarith)
  obtain ⟨hcR1, hcR2⟩ := hchi ((n : ℝ) + 1 / 2) (by linarith) (by linarith)
  have hxlo : xiStar < x := lt_of_lt_of_le hcL1 hxL
  have hxhi : x ≤ xiStar + 1 := hxR.trans hcR2
  have hxg : x ∈ Icc (xiStar - ρg) (xiStar + 1) := ⟨by linarith, hxhi⟩
  have hxd : x ∈ Icc (xiStar - ρd) (xiStar + 1) := ⟨by linarith, hxhi⟩
  -- the sigma-hat cell
  have hcellL : s ((n : ℝ) - 1 / 2) ≤ sigmaHat P.toCutoffParams c x := by
    rw [hs _ (by linarith) (by linarith)]
    exact (hsig c hcs _ ⟨by linarith, by linarith⟩ x ⟨by linarith, by linarith⟩).1 hxL
  have hcellR : sigmaHat P.toCutoffParams c x ≤ s ((n : ℝ) + 1 / 2) := by
    rw [hs _ (by linarith) (by linarith)]
    exact (hsig c hcs x ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩).1 hxR
  -- weight at n
  have hnn0 : P.n0 < n := by omega
  have h2a0 : 2 * a0 ≤ (n : ℝ) := by linarith
  have hn2' : 2 ≤ n := by omega
  have hlam_n : lam c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ 1 := by
    have hnk : (n : ℝ) ≤ kTip * c / 10 := by
      have := mul_le_mul_of_nonneg_right hν hc0.le
      have h2 : P.ν0 * c ≤ kTip / 10 * c := this
      linarith
    exact lam_rpow_le_one hc0 hn0r hnk
  have hwn : w n / s1 n ^ 2 ≤ Wb * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) := by
    have h := hwb c hcw hE1 hCe hlow s s1 s2 s3 (max C0 Mg) hS' hs n hn2' hnN2
    rw [hwe n hnn0 h2a0 hnN, div_le_iff₀ (by have := hS'.pos n (by linarith); positivity)]
    exact h
  have hWn : Wb * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) ≤ c0 := by
    calc _ ≤ Wb * 1 := mul_le_mul_of_nonneg_left hlam_n hWb
      _ ≤ c0 := by rw [mul_one]; exact le_max_left _ _
  -- gamma
  set γ : ℝ → ℝ := fun a => Gam (tauHat P.toCutoffParams c) (deriv (tauHat P.toCutoffParams c))
    (deriv (deriv (tauHat P.toCutoffParams c))) (lam c) x (chiTilde P.toCutoffParams c a) with hγ
  have hgn := hgam c hcg x hxg n M hn2' (by omega) (by omega)
  have hγn : |γ n| ≤ max C0 Mg * lam c := by
    refine hgn.1.trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hlam.le
  -- weights at the sites
  set Jc : ℝ := Jc' * (c⁻¹ * Real.log c + 1 / (N : ℝ) ^ 2) with hJc
  have hlogc : 0 ≤ Real.log c := Real.log_nonneg hc1
  have hJc0 : 0 ≤ Jc := by positivity
  have hsd' := hsd c hcsd hE1 hCe hlow
  obtain ⟨-, hsite⟩ := hsd'
  have hjf : ∀ m ∈ Finset.Icc 1 M, ∀ j : ℕ, ((j : ℝ) = n + m ∨ (j : ℝ) = n - m) →
      2 ≤ j ∧ j ≤ 2 * N ∧ P.n0 < j ∧ 2 * a0 ≤ (j : ℝ) ∧ 2 * (j : ℝ) ≤ 3 * N ∧ |(j : ℝ) - n| ≤ n / 2 ∧
      x ≠ chiTilde P.toCutoffParams c (j : ℝ) := by
    intro m hm j hj
    obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.1 hm
    obtain ⟨hj2, hjN2, hjn0, hja0, hj32, hjd, hnj⟩ := site_index_facts hn16 hnN hM hn1b h4a hm1 hmM hj
    have hjN : (j : ℝ) ≤ 2 * N := by exact_mod_cast hjN2
    exact ⟨hj2, hjN2, hjn0, hja0, hj32, hjd, hgapne c hcl n j x hn2' hj2 hjN (by linarith) hnj hxL hxR⟩
  have hper : ∀ m ∈ Finset.Icc 1 M, ∀ j : ℕ, ((j : ℝ) = n + m ∨ (j : ℝ) = n - m) →
      s j = sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c (j : ℝ)) ∧
        dHat P c j x ≠ 0 ∧ |w j - epsHat P c j ^ 2| ≤ (fun _ : ℕ => Jc) m * s1 n ^ 2 ∧
        γ j = deriv (deriv (tauHat P.toCutoffParams c)) (chiTilde P.toCutoffParams c (j : ℝ)) /
          deriv (tauHat P.toCutoffParams c) (chiTilde P.toCutoffParams c (j : ℝ)) *
          (x - chiTilde P.toCutoffParams c (j : ℝ)) / (sigmaHat P.toCutoffParams c x - s j) := by
    intro m hm j hj
    obtain ⟨hj2, hj2N, hjn0, hja0, hj32, hjd, hjx⟩ := hjf m hm j hj
    have hj1 : (1 : ℝ) ≤ j := by have : (2 : ℝ) ≤ j := by exact_mod_cast hj2
                                 linarith
    have hjN : (j : ℝ) ≤ 2 * N := by exact_mod_cast hj2N
    have hsj : s j = sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c (j : ℝ)) := hs _ hj1 hjN
    refine ⟨hsj, ?_, ?_, ?_⟩
    · have hcj := hchi (j : ℝ) hj1 hjN
      exact htau c hct x _ ⟨hxlo.le, hxhi⟩ ⟨hcj.1.le, hcj.2⟩ hjx
    · by_cases hjN' : j ≤ N
      · rw [hwe j hjn0 hja0 hjN']
        simp only [sub_self, abs_zero]
        positivity
      · push Not at hjN'
        have hb := hwb' j hjN' (by exact_mod_cast hj32)
        have hcoef : 0 ≤ Cθ * (c ^ (-1 : ℝ) * Real.log c + 1 / (N : ℝ) ^ 2) := by
          have : 0 ≤ c ^ (-1 : ℝ) := Real.rpow_nonneg hc0.le _
          positivity
        have h2 := w_dev_le hS' hn2 hjd hcoef hb
        have e : Cθ * (c ^ (-1 : ℝ) * Real.log c + 1 / (N : ℝ) ^ 2) * Real.exp (2 * max C0 Mg) = Jc := by
          rw [hJc, hJc', Real.rpow_neg_one]; ring
        rw [e] at h2
        exact h2
    · have hjx' : chiTilde P.toCutoffParams c (j : ℝ) ≠ x := fun h => hjx h.symm
      rw [hsj]
      exact gam_eq P.toCutoffParams hc0 hjx'
  have hγlip : ∀ m ∈ Finset.Icc 1 M, |γ ((n : ℝ) + m) - γ n| ≤ max C0 Mg * lam c * m / n ∧
      |γ ((n : ℝ) - m) - γ n| ≤ max C0 Mg * lam c * m / n := by
    intro m hm
    obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.1 hm
    have h := hgam c hcg x hxg n m hn2' (by omega) (by omega)
    have hnn : 0 ≤ lam c * m / n := by positivity
    have e : ∀ A : ℝ, A * lam c * m / n = A * (lam c * m / n) := fun A => by ring
    have h2 : Mg * (lam c * m / n) ≤ max C0 Mg * (lam c * m / n) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hnn
    obtain ⟨-, h1, h3⟩ := h
    rw [e Mg] at h1 h3
    rw [e]
    exact ⟨h1.trans h2, h3.trans h2⟩
  have hmain := hpair P hc0 s s1 s2 s3 w w1 w2 γ (fun _ => Jc) hS' hW' n M x (Wb * (lam c * (n : ℝ) ^ (2 / 3 : ℝ))) hnr hM1 hMn hcellL hcellR hwn
    hWn hγn (fun m _ => hJc0) hper hγlip
  -- the drift remainders
  have hdrift := hdr c hcd n M x hxd (by
    intro m hm j hj
    have hj' : (j : ℝ) = n + m ∨ (j : ℝ) = n - m := by
      rcases hj with h | h
      · left; rw [h]; push_cast; ring
      · right; rw [h]
        obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.1 hm
        rw [Nat.cast_sub (by omega)]
    obtain ⟨hj2, hj2N, -, -, -, -, hjx⟩ := hjf m hm j hj'
    obtain ⟨hci, -, he0, he8, heE, heB⟩ := hsite j hj2 hj2N
    exact ⟨hci, hjx, he0, he8, heE, heB⟩)
  -- assemble
  have hs1n := hb c hcb s s1 s2 s3 (max C0 Mg) hS' hs n hn2' hnN2
  obtain ⟨q, hq, hq3, hq1, hq2, -⟩ := rpow_cube_data hn0r
  have hrq : (n : ℝ) ^ (-(1 / 3) : ℝ) = q⁻¹ := by rw [Real.rpow_neg hn0r.le, hq1]
  rw [hrq] at hs1n
  rw [hrq, hq1]
  have hlq : lam c * q ^ 2 ≤ 1 := by rw [← hq2]; exact hlam_n
  have hs1p := hS'.pos n (by linarith)
  have hMn' : (M : ℝ) ≤ n := by linarith
  have hMc : (M : ℝ) ≤ c := by linarith
  -- the three terms
  have hT1 : C1 * lam c * s1 n * (Wb * (lam c * (n : ℝ) ^ (2 / 3 : ℝ))) ≤ (C1 * Bs * Wb) * (lam c ^ 2 * q) := by
    rw [hq2]
    have h1 : C1 * lam c * s1 n * (Wb * (lam c * q ^ 2)) ≤ C1 * lam c * (Bs * q⁻¹) * (Wb * (lam c * q ^ 2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1n (by positivity)) (by positivity)
    refine h1.trans (le_of_eq ?_)
    field_simp
  have hT2 : Cd * (lam c ^ 3 * M) ≤ Cd * (lam c ^ 2 * q) := by
    refine mul_le_mul_of_nonneg_left ?_ hCd
    have : lam c ^ 3 * M ≤ lam c ^ 3 * (q ^ 3) := by rw [hq3]; exact mul_le_mul_of_nonneg_left hMn' (by positivity)
    refine this.trans ?_
    have e : lam c ^ 3 * q ^ 3 = (lam c ^ 2 * q) * (lam c * q ^ 2) := by ring
    rw [e]
    calc _ ≤ (lam c ^ 2 * q) * 1 := mul_le_mul_of_nonneg_left hlq (by positivity)
      _ = _ := by ring
  have hsumJ : ∑ m ∈ Finset.Icc 1 M, (fun _ : ℕ => Jc) m / (m : ℝ) ≤
      Jc' * max 1 (4 / P.ν0 ^ 2) * (c⁻¹ * (1 + Real.log c) ^ 2) := by
    have h1 : ∑ m ∈ Finset.Icc 1 M, (fun _ : ℕ => Jc) m / (m : ℝ) = Jc * ∑ m ∈ Finset.Icc 1 M, 1 / (m : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_; ring
    rw [h1]
    have h2 := UpperE6.harm_le' M
    have h3 := J_decay P.ν0_pos hc1 (hNge.2) hM1 hMc
    calc Jc * ∑ m ∈ Finset.Icc 1 M, 1 / (m : ℝ) ≤ Jc * (1 + Real.log M) := mul_le_mul_of_nonneg_left h2 hJc0
      _ = Jc' * ((c⁻¹ * Real.log c + 1 / (N : ℝ) ^ 2) * (1 + Real.log M)) := by rw [hJc]; ring
      _ ≤ Jc' * (max 1 (4 / P.ν0 ^ 2) * (c⁻¹ * (1 + Real.log c) ^ 2)) := mul_le_mul_of_nonneg_left h3 hJc'0
      _ = _ := by ring
  have hT3 : C1 * lam c * s1 n * ∑ m ∈ Finset.Icc 1 M, (fun _ : ℕ => Jc) m / (m : ℝ) ≤
      (C1 * Bs * Jc' * max 1 (4 / P.ν0 ^ 2)) * (lam c * q⁻¹ * (c⁻¹ * (1 + Real.log c) ^ 2)) := by
    have hlog : 0 ≤ Real.log c := Real.log_nonneg hc1
    have h1 : C1 * lam c * s1 n * ∑ m ∈ Finset.Icc 1 M, (fun _ : ℕ => Jc) m / (m : ℝ) ≤
        C1 * lam c * (Bs * q⁻¹) * (Jc' * max 1 (4 / P.ν0 ^ 2) * (c⁻¹ * (1 + Real.log c) ^ 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs1n (by positivity)) hsumJ
        (Finset.sum_nonneg fun m _ => div_nonneg hJc0 (by positivity)) (by positivity)
    refine h1.trans (le_of_eq ?_)
    ring
  have hX1 : 0 ≤ lam c ^ 2 * q := by positivity
  have hX2 : 0 ≤ lam c * q⁻¹ * (c⁻¹ * (1 + Real.log c) ^ 2) := by
    have : 0 ≤ Real.log c := Real.log_nonneg hc1
    positivity
  have hcoef1 : 0 ≤ C1 * Bs * Wb := by positivity
  have hcoef3 : 0 ≤ C1 * Bs * Jc' * max 1 (4 / P.ν0 ^ 2) := by positivity
  calc |∑ m ∈ Finset.Icc 1 (n / 4), (XiDet P c (n + m) x + XiDet P c (n - m) x)|
      ≤ _ := hmain
    _ ≤ (C1 * Bs * Wb) * (lam c ^ 2 * q) + Cd * (lam c ^ 2 * q) +
        (C1 * Bs * Jc' * max 1 (4 / P.ν0 ^ 2)) * (lam c * q⁻¹ * (c⁻¹ * (1 + Real.log c) ^ 2)) := by
        have := add_le_add (add_le_add hT1 (hdrift.trans hT2)) hT3
        linarith only [this]
    _ ≤ (C1 * Bs * Wb + Cd + C1 * Bs * Jc' * max 1 (4 / P.ν0 ^ 2)) *
        (lam c ^ 2 * q + lam c * q⁻¹ * (c⁻¹ * (1 + Real.log c) ^ 2)) := by
        have := mul_nonneg hcoef1 hX2
        have := mul_nonneg hCd hX2
        have := mul_nonneg hcoef3 hX1
        nlinarith only [this, ‹0 ≤ C1 * Bs * Wb * (lam c * q⁻¹ * (c⁻¹ * (1 + Real.log c) ^ 2))›,
          ‹0 ≤ Cd * (lam c * q⁻¹ * (c⁻¹ * (1 + Real.log c) ^ 2))›]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_cell_pair_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_cell_pair_ref

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem eps_le_spacing_refOf (D : UpperDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) (Ce : ℝ) : ∃ Wb c1 : ℝ, 0 ≤ Wb ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < coshm1Of D P c k ∧ etaOf D P c k < 1 / 4 ∧ 0 ≤ epsPrimeOf D P c k ∧ epsPrimeOf D P c k ≤ 1 / 8) →
      (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
        etaOf D P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → etaOf D P c k ^ 2 ≤ lam c) →
      ∀ (s s1 s2 s3 : ℝ → ℝ) (C0 : ℝ), ScaleHyp s s1 s2 s3 C0 →
      (∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) →
        s a = sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c a)) →
      ∀ n : ℕ, 2 ≤ n → n + 1 ≤ 2 * Nsplit P.toCutoffParams c →
        epsHatOf D P c n ^ 2 ≤ Wb * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) * s1 n ^ 2 := by
  obtain ⟨c1a, hc1a, ha⟩ := s1_eq_of_chartOf D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨L, U, c1d, hL, hU, hc1d, hd⟩ := chiTilde_deriv_two_sidedOf D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨K, hK, c1x, hc1x, hsz⟩ := chiShOf_sizes D.toOuterStripDatum P.toCutoffParams
  obtain ⟨C0', c1s, hc1s, hs'⟩ := chiTildeOf_scaleHyp D.toOuterTipDatum P.toCutoffParams hν
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  refine ⟨max Ce 1 * (K * L) ^ 2, max (max (max c1a c1d) (max c1x c1s)) (2 / P.ν0), by positivity, ?_, fun c hc hE hCe hlow s s1 s2 s3 C0 hs hsig n hn hnN => ?_⟩
  · have := le_max_left c1a c1d
    have := le_max_left (max c1a c1d) (max c1x c1s)
    linarith [le_max_left (max (max c1a c1d) (max c1x c1s)) (2 / P.ν0), hc1a]
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hca, hcd⟩, hcx, hcs⟩, hcν⟩ := hc
  have hc0 : 0 < c := by linarith [hc1a]
  have hl := lam_pos7 hc0
  obtain ⟨hs1, hD⟩ := ha c hca s s1 s2 s3 C0 hs hsig n hn hnN
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnN' : (n : ℝ) + 1 ≤ 2 * Nsplit P.toCutoffParams c := by exact_mod_cast hnN
  obtain ⟨hcoshm, hη4, he0, he8⟩ := hE n hn
  have hη0 : 0 ≤ etaOf D P c n := UpperE6.etaOf_nonneg D P c n
  have hep : epsPrimeOf D P c n = etaOf D P c n * xj1Of D.toOuterStripDatum P.toCutoffParams c (n : ℝ) := by
    unfold epsPrimeOf xj1Of; rw [div_eq_mul_inv]
  -- n ≤ kTip/4 c
  have hNle : (Nsplit P.toCutoffParams c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hn4 : (n : ℝ) ≤ kTip / 4 * c := by
    have := mul_le_mul_of_nonneg_right hν hc0.le
    nlinarith only [hnN', hNle, this, hc0, hk]
  obtain ⟨-, -, -, -, -, hx0, -, hxK, -, -⟩ := hsz c hcx (n : ℝ) (by linarith) hn4
  obtain ⟨h0, -⟩ := hd c hcd (n : ℝ) (by linarith) (by linarith)
  have hc'0 : 0 ≤ deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n := ((hs' c hcs).pos n (by linarith)).le
  have hxj : xj1Of D.toOuterStripDatum P.toCutoffParams c (n : ℝ) ≤ K * L * deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n := by
    have h1 : (n : ℝ) * xj1Of D.toOuterStripDatum P.toCutoffParams c (n : ℝ) ≤ K * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) := hxK
    have h2 : K * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) ≤ K * (L * ((n : ℝ) * deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n)) :=
      mul_le_mul_of_nonneg_left h0 (by linarith)
    have h3 : (n : ℝ) * xj1Of D.toOuterStripDatum P.toCutoffParams c (n : ℝ) ≤ (n : ℝ) * (K * L * deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n) := by
      nlinarith only [h1, h2]
    exact le_of_mul_le_mul_left h3 hn0
  have hηsq : etaOf D P c n ^ 2 ≤ max Ce 1 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) := by
    have hu : 1 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hlu : 0 ≤ lam c * (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
    by_cases hn0' : P.n0 < n
    · have := hCe n hn0' (by omega)
      calc etaOf D P c n ^ 2 ≤ Ce * lam c * (n : ℝ) ^ (2 / 3 : ℝ) := this
        _ = Ce * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hlu
    · have := hlow n hn (by omega)
      calc etaOf D P c n ^ 2 ≤ lam c := this
        _ = 1 * lam c := by ring
        _ ≤ 1 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hlu
  have hε : epsPrimeOf D P c n ^ 2 ≤ max Ce 1 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) * ((K * L) ^ 2 * deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n ^ 2) := by
    rw [hep, mul_pow]
    have h2 : xj1Of D.toOuterStripDatum P.toCutoffParams c (n : ℝ) ^ 2 ≤ (K * L * deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n) ^ 2 :=
      pow_le_pow_left₀ hx0.le hxj 2
    calc etaOf D P c n ^ 2 * xj1Of D.toOuterStripDatum P.toCutoffParams c (n : ℝ) ^ 2 ≤
        (max Ce 1 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ))) * (K * L * deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n) ^ 2 :=
          mul_le_mul hηsq h2 (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hε0 : 0 ≤ epsPrimeOf D P c n := he0
  have hεt := epsTil_eqOf D P hc0 n
  have hεhat : epsHatOf D P c n = deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c n) * epsPrimeOf D P c n / lam c := by
    have : lam c * epsHatOf D P c n = epsTilOf D P c n := rfl
    rw [hεt] at this
    field_simp
    linarith
  rw [hεhat, hs1]
  set Dd := deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c n)
  have hD0 : 0 < Dd := by linarith
  have e1 : (Dd * epsPrimeOf D P c n / lam c) ^ 2 = (Dd / lam c) ^ 2 * epsPrimeOf D P c n ^ 2 := by ring
  have e2 : (Dd * deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n / lam c) ^ 2 =
      (Dd / lam c) ^ 2 * deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n ^ 2 := by ring
  rw [e1, e2]
  calc (Dd / lam c) ^ 2 * epsPrimeOf D P c n ^ 2 ≤ (Dd / lam c) ^ 2 * (max Ce 1 * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) *
        ((K * L) ^ 2 * deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) n ^ 2)) :=
        mul_le_mul_of_nonneg_left hε (by positivity)
    _ = _ := by ring


theorem driftRem_sum_refOf (D : UpperDatum) (P : UpperParams) (E B : ℝ) (hE : 0 ≤ E) (hB : 0 ≤ B) :
    ∃ ρ C c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ (n M : ℕ) (x : ℝ),
      x ∈ Icc (xiStar - ρ) (xiStar + 1) →
      (∀ m ∈ Finset.Icc 1 M, ∀ j : ℕ, (j = n + m ∨ j = n - m) →
        chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ) ∈ Icc xiStar (xiStar + 1) ∧ x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ) ∧
        0 < epsPrimeOf D P c j ∧ epsPrimeOf D P c j ≤ 1 / 8 ∧ epsPrimeOf D P c j ^ 2 ≤ E * lam c ^ 3 ∧
        epsTilOf D P c j ^ 2 ≤ B ^ 2 * epsPrimeOf D P c j ^ 2) →
      ∑ m ∈ Finset.Icc 1 M, (|driftRemOf D P c (n + m) x| + |driftRemOf D P c (n - m) x|) ≤
        C * (lam c ^ 3 * M) := by
  obtain ⟨ρ, A1, A2, c1, hρ, hρξ, hA1, hA2, hc1, h⟩ := driftRem_leOf D P
  refine ⟨ρ, 2 * ((A1 + A2 * B ^ 2) * E), c1, hρ, hρξ, by positivity, hc1, fun c hc n M x hx hdat => ?_⟩
  have hsite : ∀ m ∈ Finset.Icc 1 M, ∀ j : ℕ, (j = n + m ∨ j = n - m) →
      |driftRemOf D P c j x| ≤ (A1 + A2 * B ^ 2) * E * lam c ^ 3 := by
    intro m hm j hj
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hdat m hm j hj
    refine (h c hc hx h1 h2 h3 h4).trans ?_
    calc A1 * epsPrimeOf D P c j ^ 2 + A2 * epsTilOf D P c j ^ 2 ≤ A1 * (E * lam c ^ 3) + A2 * (B ^ 2 * (E * lam c ^ 3)) := by
          apply add_le_add (mul_le_mul_of_nonneg_left h5 hA1)
          exact mul_le_mul_of_nonneg_left (h6.trans (mul_le_mul_of_nonneg_left h5 (sq_nonneg B))) hA2
      _ = _ := by ring
  have hterm : ∀ m ∈ Finset.Icc 1 M, |driftRemOf D P c (n + m) x| + |driftRemOf D P c (n - m) x| ≤
      2 * ((A1 + A2 * B ^ 2) * E * lam c ^ 3) := fun m hm =>
    by have := hsite m hm (n + m) (Or.inl rfl); have := hsite m hm (n - m) (Or.inr rfl); linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  refine le_of_eq ?_
  ring


theorem xiDet_cell_pair_refOf (D : UpperDatum) : ∃ νs : ℝ, 0 < νs ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs → Km P.ν0 ≤ P.Kδ →
    2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce : ℝ, ∃ (C : ℝ) (n1 : ℕ) (c1 : ℝ), 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < coshm1Of D P c k ∧ etaOf D P c k < 1 / 4 ∧ 0 ≤ epsPrimeOf D P c k ∧ epsPrimeOf D P c k ≤ 1 / 8) →
      (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
        etaOf D P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → etaOf D P c k ^ 2 ≤ lam c) →
      ∀ (n : ℕ) (x : ℝ), n1 ≤ n → n ≤ Nsplit P.toCutoffParams c →
        chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) + 1 / 2) →
      |∑ m ∈ Finset.Icc 1 (n / 4), (XiDetOf D P c (n + m) x + XiDetOf D P c (n - m) x)| ≤
        C * (lam c ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) +
          lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) * (c⁻¹ * (1 + Real.log c) ^ 2)) := by
  obtain ⟨a0, ha0, νs0, hνs0, Km, hI⟩ := e7_interpOf D
  have hk := kTip_pos
  refine ⟨min νs0 (kTip / 10), lt_min hνs0 (by positivity), Km, fun P hνs hK hCI Ce => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hνs.trans (min_le_right _ _)
  have hν0 := P.ν0_pos
  obtain ⟨C0, hC0, hP⟩ := hI P.toCutoffParams (hνs.trans (min_le_left _ _))
  obtain ⟨Cθ, c1I, hCθ, hc1I, hcI⟩ := hP P rfl hK hCI
  clear hI hP
  obtain ⟨ρg, Mg, c1g, hρg, hρgξ, hMg, hc1g, hgam⟩ := gamma_sitesOf D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨Wb, c1w, hWb, hc1w, hwb⟩ := eps_le_spacing_refOf D P hν Ce
  obtain ⟨Bs, c1b, hBs, hc1b, hb⟩ := scale_s1_leOf D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨E, B, Lc, c1sd, hE, hB, hLc, hc1sd, hsd⟩ := xiDet_site_dataOf D P hν (Ce := Ce)
  obtain ⟨ρd, Cd, c1d, hρd, hρdξ, hCd, hc1d, hdr⟩ := driftRem_sum_refOf D P E B hE hB
  obtain ⟨ρs, c1s, hρs, hρsξ, hc1s, hsig⟩ := sigmaHat_le_iffOf D.toOuterTipDatum P.toCutoffParams
  obtain ⟨c1t, hc1t, htau⟩ := tauHat_sub_neOf D.toOuterTipDatum P.toCutoffParams
  obtain ⟨c1l, hc1l, hgapne⟩ := cell_site_neOf D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨Bt, Kw, hBt, hKw, c1T, hc1T, htd⟩ := tilde_derivsOf D.toOuterTipDatum P.toCutoffParams hν
  set C0' : ℝ := max C0 Mg with hC0'
  have hC0'0 : 0 ≤ C0' := hC0.trans (le_max_left _ _)
  set c0 : ℝ := max Wb 1 with hc0def
  obtain ⟨C1, n1a, hC1, hpair⟩ := xiDet_pair_sum_wOf D (C0 := C0') (c0 := c0) hC0'0 (le_max_right _ _)
  set Jc' : ℝ := Cθ * Real.exp (2 * C0') with hJc'
  have hJc'0 : 0 ≤ Jc' := by positivity
  refine ⟨C1 * Bs * Wb + Cd + C1 * Bs * Jc' * max 1 (4 / P.ν0 ^ 2), max ⌈n1a⌉₊ (max (2 * P.n0 + 2) (max ⌈4 * a0⌉₊ 16)),
    max c1I (max c1g (max c1w (max c1b (max c1sd (max c1d (max c1s (max c1t (max c1l (max c1T (2 / P.ν0)))))))))),
    by positivity, ?_, fun c hc hE1 hCe hlow n x hn1 hnN hxL hxR => ?_⟩
  · have := le_max_left c1I (max c1g (max c1w (max c1b (max c1sd (max c1d (max c1s (max c1t (max c1l (max c1T (2 / P.ν0))))))))))
    linarith
  simp only [max_le_iff] at hc hn1
  obtain ⟨hcI', hcg, hcw, hcb, hcsd, hcd, hcs, hct, hcl, hcT, hcν⟩ := hc
  obtain ⟨hn1a, hn1b, hn1c, hn1d⟩ := hn1
  have hc1 : 1 ≤ c := hc1I.trans hcI'
  have hc0 : 0 < c := by linarith
  have hlam := lam_pos7 hc0
  set N := Nsplit P.toCutoffParams c with hN
  have hNge := nsplit_ge P.toCutoffParams hcν
  have hNle : (N : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hNc : (N : ℝ) ≤ c := by
    have : P.ν0 * c ≤ 1 * c := mul_le_mul_of_nonneg_right P.ν0_lt_one.le hc0.le
    linarith
  have hN1 : (1 : ℝ) ≤ N := hNge.1
  have hnr : n1a ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn1a)
  have h4a : 4 * a0 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn1c)
  have hn16 : 16 ≤ n := hn1d
  have hn2 : (2 : ℝ) ≤ n := by have : (2 : ℕ) ≤ n := by omega
                               exact_mod_cast this
  have hn0r : (0 : ℝ) < n := by linarith
  set M := n / 4 with hM
  have hM1 : 1 ≤ M := by omega
  have h4M : 4 * M ≤ n := by omega
  have hMr : 4 * (M : ℝ) ≤ n := by exact_mod_cast h4M
  have hMn : 2 * (M : ℝ) ≤ n := by linarith [(by exact_mod_cast hM1 : (1 : ℝ) ≤ M)]
  have hnNr : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hMN : M ≤ N := by omega
  have hnN2 : n + 1 ≤ 2 * N := by omega
  have hnN2r : (n : ℝ) + 1 ≤ 2 * N := by exact_mod_cast hnN2
  -- the interpolated curves
  obtain ⟨s, s1, s2, s3, w, w1, w2, hS, hs, hW, hwe, hwb'⟩ := hcI c hcI'
  have hS' := scaleHyp_enlarge hS (le_max_left C0 Mg)
  have hW' := weightHyp_enlarge hW (le_max_left C0 Mg)
  -- real-index chart facts
  obtain ⟨t1, t2, t3, hCh, hbd, hk'⟩ := htd c hcT
  have hKc : 0 < Kw / c := by positivity
  have hchi : ∀ a : ℝ, 1 ≤ a → a ≤ 2 * N →
      xiStar < chiTildeOf D.toOuterTipDatum P.toCutoffParams c a ∧ chiTildeOf D.toOuterTipDatum P.toCutoffParams c a ≤ xiStar + 1 := fun a h1 h2 => by
    obtain ⟨h, h', -, -⟩ := hk' a h1 h2
    exact ⟨by linarith, h'⟩
  obtain ⟨hcL1, hcL2⟩ := hchi ((n : ℝ) - 1 / 2) (by linarith) (by linarith)
  obtain ⟨hcR1, hcR2⟩ := hchi ((n : ℝ) + 1 / 2) (by linarith) (by linarith)
  have hxlo : xiStar < x := lt_of_lt_of_le hcL1 hxL
  have hxhi : x ≤ xiStar + 1 := hxR.trans hcR2
  have hxg : x ∈ Icc (xiStar - ρg) (xiStar + 1) := ⟨by linarith, hxhi⟩
  have hxd : x ∈ Icc (xiStar - ρd) (xiStar + 1) := ⟨by linarith, hxhi⟩
  -- the sigma-hat cell
  have hcellL : s ((n : ℝ) - 1 / 2) ≤ sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x := by
    rw [hs _ (by linarith) (by linarith)]
    exact (hsig c hcs _ ⟨by linarith, by linarith⟩ x ⟨by linarith, by linarith⟩).1 hxL
  have hcellR : sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x ≤ s ((n : ℝ) + 1 / 2) := by
    rw [hs _ (by linarith) (by linarith)]
    exact (hsig c hcs x ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩).1 hxR
  -- weight at n
  have hnn0 : P.n0 < n := by omega
  have h2a0 : 2 * a0 ≤ (n : ℝ) := by linarith
  have hn2' : 2 ≤ n := by omega
  have hlam_n : lam c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ 1 := by
    have hnk : (n : ℝ) ≤ kTip * c / 10 := by
      have := mul_le_mul_of_nonneg_right hν hc0.le
      have h2 : P.ν0 * c ≤ kTip / 10 * c := this
      linarith
    exact lam_rpow_le_one hc0 hn0r hnk
  have hwn : w n / s1 n ^ 2 ≤ Wb * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) := by
    have h := hwb c hcw hE1 hCe hlow s s1 s2 s3 (max C0 Mg) hS' hs n hn2' hnN2
    rw [hwe n hnn0 h2a0 hnN, div_le_iff₀ (by have := hS'.pos n (by linarith); positivity)]
    exact h
  have hWn : Wb * (lam c * (n : ℝ) ^ (2 / 3 : ℝ)) ≤ c0 := by
    calc _ ≤ Wb * 1 := mul_le_mul_of_nonneg_left hlam_n hWb
      _ ≤ c0 := by rw [mul_one]; exact le_max_left _ _
  -- gamma
  set γ : ℝ → ℝ := fun a => Gam (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c))
    (deriv (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c))) (lam c) x (chiTildeOf D.toOuterTipDatum P.toCutoffParams c a) with hγ
  have hgn := hgam c hcg x hxg n M hn2' (by omega) (by omega)
  have hγn : |γ n| ≤ max C0 Mg * lam c := by
    refine hgn.1.trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hlam.le
  -- weights at the sites
  set Jc : ℝ := Jc' * (c⁻¹ * Real.log c + 1 / (N : ℝ) ^ 2) with hJc
  have hlogc : 0 ≤ Real.log c := Real.log_nonneg hc1
  have hJc0 : 0 ≤ Jc := by positivity
  have hsd' := hsd c hcsd hE1 hCe hlow
  obtain ⟨-, hsite⟩ := hsd'
  have hjf : ∀ m ∈ Finset.Icc 1 M, ∀ j : ℕ, ((j : ℝ) = n + m ∨ (j : ℝ) = n - m) →
      2 ≤ j ∧ j ≤ 2 * N ∧ P.n0 < j ∧ 2 * a0 ≤ (j : ℝ) ∧ 2 * (j : ℝ) ≤ 3 * N ∧ |(j : ℝ) - n| ≤ n / 2 ∧
      x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ) := by
    intro m hm j hj
    obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.1 hm
    obtain ⟨hj2, hjN2, hjn0, hja0, hj32, hjd, hnj⟩ := site_index_facts hn16 hnN hM hn1b h4a hm1 hmM hj
    have hjN : (j : ℝ) ≤ 2 * N := by exact_mod_cast hjN2
    exact ⟨hj2, hjN2, hjn0, hja0, hj32, hjd, hgapne c hcl n j x hn2' hj2 hjN (by linarith) hnj hxL hxR⟩
  have hper : ∀ m ∈ Finset.Icc 1 M, ∀ j : ℕ, ((j : ℝ) = n + m ∨ (j : ℝ) = n - m) →
      s j = sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) ∧
        dHatOf D P c j x ≠ 0 ∧ |w j - epsHatOf D P c j ^ 2| ≤ (fun _ : ℕ => Jc) m * s1 n ^ 2 ∧
        γ j = deriv (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c)) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) /
          deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) *
          (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) / (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - s j) := by
    intro m hm j hj
    obtain ⟨hj2, hj2N, hjn0, hja0, hj32, hjd, hjx⟩ := hjf m hm j hj
    have hj1 : (1 : ℝ) ≤ j := by have : (2 : ℝ) ≤ j := by exact_mod_cast hj2
                                 linarith
    have hjN : (j : ℝ) ≤ 2 * N := by exact_mod_cast hj2N
    have hsj : s j = sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) := hs _ hj1 hjN
    refine ⟨hsj, ?_, ?_, ?_⟩
    · have hcj := hchi (j : ℝ) hj1 hjN
      exact htau c hct x _ ⟨hxlo.le, hxhi⟩ ⟨hcj.1.le, hcj.2⟩ hjx
    · by_cases hjN' : j ≤ N
      · rw [hwe j hjn0 hja0 hjN']
        simp only [sub_self, abs_zero]
        positivity
      · push Not at hjN'
        have hb := hwb' j hjN' (by exact_mod_cast hj32)
        have hcoef : 0 ≤ Cθ * (c ^ (-1 : ℝ) * Real.log c + 1 / (N : ℝ) ^ 2) := by
          have : 0 ≤ c ^ (-1 : ℝ) := Real.rpow_nonneg hc0.le _
          positivity
        have h2 := w_dev_le hS' hn2 hjd hcoef hb
        have e : Cθ * (c ^ (-1 : ℝ) * Real.log c + 1 / (N : ℝ) ^ 2) * Real.exp (2 * max C0 Mg) = Jc := by
          rw [hJc, hJc', Real.rpow_neg_one]; ring
        rw [e] at h2
        exact h2
    · have hjx' : chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ) ≠ x := fun h => hjx h.symm
      rw [hsj]
      exact gam_eqOf D.toOuterTipDatum P.toCutoffParams hc0 hjx'
  have hγlip : ∀ m ∈ Finset.Icc 1 M, |γ ((n : ℝ) + m) - γ n| ≤ max C0 Mg * lam c * m / n ∧
      |γ ((n : ℝ) - m) - γ n| ≤ max C0 Mg * lam c * m / n := by
    intro m hm
    obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.1 hm
    have h := hgam c hcg x hxg n m hn2' (by omega) (by omega)
    have hnn : 0 ≤ lam c * m / n := by positivity
    have e : ∀ A : ℝ, A * lam c * m / n = A * (lam c * m / n) := fun A => by ring
    have h2 : Mg * (lam c * m / n) ≤ max C0 Mg * (lam c * m / n) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hnn
    obtain ⟨-, h1, h3⟩ := h
    rw [e Mg] at h1 h3
    rw [e]
    exact ⟨h1.trans h2, h3.trans h2⟩
  have hmain := hpair P hc0 s s1 s2 s3 w w1 w2 γ (fun _ => Jc) hS' hW' n M x (Wb * (lam c * (n : ℝ) ^ (2 / 3 : ℝ))) hnr hM1 hMn hcellL hcellR hwn
    hWn hγn (fun m _ => hJc0) hper hγlip
  -- the drift remainders
  have hdrift := hdr c hcd n M x hxd (by
    intro m hm j hj
    have hj' : (j : ℝ) = n + m ∨ (j : ℝ) = n - m := by
      rcases hj with h | h
      · left; rw [h]; push_cast; ring
      · right; rw [h]
        obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.1 hm
        rw [Nat.cast_sub (by omega)]
    obtain ⟨hj2, hj2N, -, -, -, -, hjx⟩ := hjf m hm j hj'
    obtain ⟨hci, -, he0, he8, heE, heB⟩ := hsite j hj2 hj2N
    exact ⟨hci, hjx, he0, he8, heE, heB⟩)
  -- assemble
  have hs1n := hb c hcb s s1 s2 s3 (max C0 Mg) hS' hs n hn2' hnN2
  obtain ⟨q, hq, hq3, hq1, hq2, -⟩ := rpow_cube_data hn0r
  have hrq : (n : ℝ) ^ (-(1 / 3) : ℝ) = q⁻¹ := by rw [Real.rpow_neg hn0r.le, hq1]
  rw [hrq] at hs1n
  rw [hrq, hq1]
  have hlq : lam c * q ^ 2 ≤ 1 := by rw [← hq2]; exact hlam_n
  have hs1p := hS'.pos n (by linarith)
  have hMn' : (M : ℝ) ≤ n := by linarith
  have hMc : (M : ℝ) ≤ c := by linarith
  -- the three terms
  have hT1 : C1 * lam c * s1 n * (Wb * (lam c * (n : ℝ) ^ (2 / 3 : ℝ))) ≤ (C1 * Bs * Wb) * (lam c ^ 2 * q) := by
    rw [hq2]
    have h1 : C1 * lam c * s1 n * (Wb * (lam c * q ^ 2)) ≤ C1 * lam c * (Bs * q⁻¹) * (Wb * (lam c * q ^ 2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1n (by positivity)) (by positivity)
    refine h1.trans (le_of_eq ?_)
    field_simp
  have hT2 : Cd * (lam c ^ 3 * M) ≤ Cd * (lam c ^ 2 * q) := by
    refine mul_le_mul_of_nonneg_left ?_ hCd
    have : lam c ^ 3 * M ≤ lam c ^ 3 * (q ^ 3) := by rw [hq3]; exact mul_le_mul_of_nonneg_left hMn' (by positivity)
    refine this.trans ?_
    have e : lam c ^ 3 * q ^ 3 = (lam c ^ 2 * q) * (lam c * q ^ 2) := by ring
    rw [e]
    calc _ ≤ (lam c ^ 2 * q) * 1 := mul_le_mul_of_nonneg_left hlq (by positivity)
      _ = _ := by ring
  have hsumJ : ∑ m ∈ Finset.Icc 1 M, (fun _ : ℕ => Jc) m / (m : ℝ) ≤
      Jc' * max 1 (4 / P.ν0 ^ 2) * (c⁻¹ * (1 + Real.log c) ^ 2) := by
    have h1 : ∑ m ∈ Finset.Icc 1 M, (fun _ : ℕ => Jc) m / (m : ℝ) = Jc * ∑ m ∈ Finset.Icc 1 M, 1 / (m : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_; ring
    rw [h1]
    have h2 := UpperE6.harm_le' M
    have h3 := J_decay P.ν0_pos hc1 (hNge.2) hM1 hMc
    calc Jc * ∑ m ∈ Finset.Icc 1 M, 1 / (m : ℝ) ≤ Jc * (1 + Real.log M) := mul_le_mul_of_nonneg_left h2 hJc0
      _ = Jc' * ((c⁻¹ * Real.log c + 1 / (N : ℝ) ^ 2) * (1 + Real.log M)) := by rw [hJc]; ring
      _ ≤ Jc' * (max 1 (4 / P.ν0 ^ 2) * (c⁻¹ * (1 + Real.log c) ^ 2)) := mul_le_mul_of_nonneg_left h3 hJc'0
      _ = _ := by ring
  have hT3 : C1 * lam c * s1 n * ∑ m ∈ Finset.Icc 1 M, (fun _ : ℕ => Jc) m / (m : ℝ) ≤
      (C1 * Bs * Jc' * max 1 (4 / P.ν0 ^ 2)) * (lam c * q⁻¹ * (c⁻¹ * (1 + Real.log c) ^ 2)) := by
    have hlog : 0 ≤ Real.log c := Real.log_nonneg hc1
    have h1 : C1 * lam c * s1 n * ∑ m ∈ Finset.Icc 1 M, (fun _ : ℕ => Jc) m / (m : ℝ) ≤
        C1 * lam c * (Bs * q⁻¹) * (Jc' * max 1 (4 / P.ν0 ^ 2) * (c⁻¹ * (1 + Real.log c) ^ 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs1n (by positivity)) hsumJ
        (Finset.sum_nonneg fun m _ => div_nonneg hJc0 (by positivity)) (by positivity)
    refine h1.trans (le_of_eq ?_)
    ring
  have hX1 : 0 ≤ lam c ^ 2 * q := by positivity
  have hX2 : 0 ≤ lam c * q⁻¹ * (c⁻¹ * (1 + Real.log c) ^ 2) := by
    have : 0 ≤ Real.log c := Real.log_nonneg hc1
    positivity
  have hcoef1 : 0 ≤ C1 * Bs * Wb := by positivity
  have hcoef3 : 0 ≤ C1 * Bs * Jc' * max 1 (4 / P.ν0 ^ 2) := by positivity
  calc |∑ m ∈ Finset.Icc 1 (n / 4), (XiDetOf D P c (n + m) x + XiDetOf D P c (n - m) x)|
      ≤ _ := hmain
    _ ≤ (C1 * Bs * Wb) * (lam c ^ 2 * q) + Cd * (lam c ^ 2 * q) +
        (C1 * Bs * Jc' * max 1 (4 / P.ν0 ^ 2)) * (lam c * q⁻¹ * (c⁻¹ * (1 + Real.log c) ^ 2)) := by
        have := add_le_add (add_le_add hT1 (hdrift.trans hT2)) hT3
        linarith only [this]
    _ ≤ (C1 * Bs * Wb + Cd + C1 * Bs * Jc' * max 1 (4 / P.ν0 ^ 2)) *
        (lam c ^ 2 * q + lam c * q⁻¹ * (c⁻¹ * (1 + Real.log c) ^ 2)) := by
        have := mul_nonneg hcoef1 hX2
        have := mul_nonneg hCd hX2
        have := mul_nonneg hcoef3 hX1
        nlinarith only [this, ‹0 ≤ C1 * Bs * Wb * (lam c * q⁻¹ * (c⁻¹ * (1 + Real.log c) ^ 2))›,
          ‹0 ≤ Cd * (lam c * q⁻¹ * (c⁻¹ * (1 + Real.log c) ^ 2))›]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.eps_le_spacing_refOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eps_le_spacing_refOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.driftRem_sum_refOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms driftRem_sum_refOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_cell_pair_refOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_cell_pair_refOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
