module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7CellRatio
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7GammaSites
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7DriftRem
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PairGlueW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Central

/-!
# FIVE-U package E7, part 35: the paired sites of one cell (E7.8c)

`xiDet_cell_pair`: for `x` in the `x`-cell `[χ̃(n - 1/2), χ̃(n + 1/2)]` of `n_1 ≤ n ≤ N`,
`|Σ_{m=1}^{n/4} (Ξ_{n+m}(x) + Ξ_{n-m}(x))| ≤ C (λ n^{-1/3} + 1/c)`, for the parameter range of `e7_interp`
(`ν_0 ≤ ν_s`, `K_δ ≥ K_m(ν_0)`, `2 C_buf + 8 ≤ C_I`), given the three E1 height clauses.  The constants `C, n_1, c_1` depend on
the parameters `P` (through `n_0`: the weights are exact only for `k > n_0`).  Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.FiveTerm.UpperE6

lemma sqrt_log_bound {c : ℝ} (hc : 1 ≤ c) : c⁻¹ * Real.log c * (1 + Real.log c) ≤ 6 := by
  have hc0 : 0 < c := by linarith
  set r := Real.sqrt c with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hc0
  have hr1 : 1 ≤ r := by rw [hr]; exact Real.one_le_sqrt.2 hc
  have hrc : r * r = c := Real.mul_self_sqrt hc0.le
  have hl : Real.log c ≤ 2 * r := by
    have : Real.log c = 2 * Real.log r := by
      rw [← hrc, Real.log_mul hr0.ne' hr0.ne']; ring
    have h2 := Real.log_le_sub_one_of_pos hr0
    linarith
  have hl0 : 0 ≤ Real.log c := Real.log_nonneg hc
  have h1 : Real.log c * (1 + Real.log c) ≤ 2 * r * (1 + 2 * r) :=
    mul_le_mul hl (by linarith) (by linarith) (by linarith)
  have h2 : 2 * r * (1 + 2 * r) ≤ 6 * c := by nlinarith only [hrc, hr1]
  calc c⁻¹ * Real.log c * (1 + Real.log c) = c⁻¹ * (Real.log c * (1 + Real.log c)) := by ring
    _ ≤ c⁻¹ * (6 * c) := mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.2 hc0.le)
    _ = 6 := by field_simp

lemma Jc_bound {c : ℝ} (hc : 1 ≤ c) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hMN : M ≤ N) (hNc : (N : ℝ) ≤ c) :
    (c⁻¹ * Real.log c + 1 / (N : ℝ) ^ 2) * (1 + Real.log M) ≤ 7 := by
  have h1 : Real.log M ≤ Real.log c := by
    apply Real.log_le_log (by exact_mod_cast hM) ((by exact_mod_cast hMN : (M : ℝ) ≤ N).trans hNc)
  have hl0 : 0 ≤ Real.log c := Real.log_nonneg hc
  have hM0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have hA := sqrt_log_bound hc
  have hc0 : 0 < c := by linarith
  have hA' : c⁻¹ * Real.log c * (1 + Real.log M) ≤ 6 := by
    refine le_trans ?_ hA
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hB : 1 / (N : ℝ) ^ 2 * (1 + Real.log M) ≤ 1 := by
    have hlm : Real.log M ≤ (M : ℝ) - 1 := Real.log_le_sub_one_of_pos (by exact_mod_cast hM)
    have hMN' : (M : ℝ) ≤ N := by exact_mod_cast hMN
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    nlinarith only [hlm, hMN', hN0]
  nlinarith only [hA', hB, add_mul (c⁻¹ * Real.log c) (1 / (N : ℝ) ^ 2) (1 + Real.log M)]


lemma cell_site_ne (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ (n j : ℕ) (x : ℝ), 2 ≤ n → 2 ≤ j → (j : ℝ) ≤ 2 * Nsplit P c → (n : ℝ) + 1 / 2 ≤ 2 * Nsplit P c →
      (n < j ∨ j < n) → chiTilde P c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTilde P c ((n : ℝ) + 1 / 2) →
      x ≠ chiTilde P c (j : ℝ) := by
  obtain ⟨Lg, c1l, hLg, hc1l, hgap⟩ := chiTilde_gap P hν
  refine ⟨c1l, hc1l, fun c hc n j x hn hj hjN hnN hnj hxL hxR hxe => ?_⟩
  have hc0 : 0 < c := by linarith
  have hlam := lam_pos7 hc0
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  rcases hnj with h | h
  · have hjn : (n : ℝ) + 1 ≤ j := by exact_mod_cast h
    have := hgap c hc ((n : ℝ) + 1 / 2) (j : ℝ) (by linarith) (by linarith) hjN
    have hpos : 0 < lam c * ((j : ℝ) - ((n : ℝ) + 1 / 2)) := mul_pos hlam (by linarith)
    have hLg' : 0 < Lg * (j : ℝ) ^ (1 / 3 : ℝ) := mul_pos hLg (Real.rpow_pos_of_pos (by linarith) _)
    have : 0 < chiTilde P c (j : ℝ) - chiTilde P c ((n : ℝ) + 1 / 2) := by
      by_contra hneg
      push Not at hneg
      nlinarith only [this, hpos, hLg', hneg, mul_nonneg hLg'.le (neg_nonneg.2 hneg)]
    linarith
  · have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast h
    have := hgap c hc (j : ℝ) ((n : ℝ) - 1 / 2) (by linarith) (by linarith) (by linarith)
    have hpos : 0 < lam c * (((n : ℝ) - 1 / 2) - j) := mul_pos hlam (by linarith)
    have hLg' : 0 < Lg * ((n : ℝ) - 1 / 2) ^ (1 / 3 : ℝ) :=
      mul_pos hLg (Real.rpow_pos_of_pos (by linarith) _)
    have : 0 < chiTilde P c ((n : ℝ) - 1 / 2) - chiTilde P c (j : ℝ) := by
      by_contra hneg
      push Not at hneg
      nlinarith only [this, hpos, hLg', hneg, mul_nonneg hLg'.le (neg_nonneg.2 hneg)]
    linarith

lemma tauHat_sub_ne (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x y : ℝ,
    x ∈ Icc xiStar (xiStar + 1) → y ∈ Icc xiStar (xiStar + 1) → x ≠ y → tauHat P c x - tauHat P c y ≠ 0 := by
  obtain ⟨ρt, c1t, hρt, hρtξ, hc1t, htau⟩ := tauHat_sub_ge P
  refine ⟨c1t, hc1t, fun c hc x y hx hy hxy h0 => ?_⟩
  have := htau c hc x ⟨by linarith [hx.1], by linarith [hx.2]⟩ y ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rw [h0, abs_zero] at this
  have h1 : |x - y| ≤ 0 := by linarith
  exact hxy (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _))))

lemma w_dev_le {s s1 s2 s3 : ℝ → ℝ} {C0 n j wj e A : ℝ} (hS : ScaleHyp s s1 s2 s3 C0) (hn : 2 ≤ n)
    (hjd : |j - n| ≤ n / 2) (hA : 0 ≤ A) (hb : |wj - e| ≤ A * s1 j ^ 2) :
    |wj - e| ≤ A * Real.exp (2 * C0) * s1 n ^ 2 := by
  have hr := hS.s1_ratio hn hjd
  have hj1 : (1 : ℝ) ≤ j := by linarith [(abs_le.mp hjd).1]
  have h1 : s1 j ^ 2 ≤ (Real.exp C0) ^ 2 * s1 n ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hS.pos j hj1).le hr.2 2
  have he : (Real.exp C0) ^ 2 = Real.exp (2 * C0) := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  refine hb.trans ?_
  calc A * s1 j ^ 2 ≤ A * ((Real.exp C0) ^ 2 * s1 n ^ 2) := mul_le_mul_of_nonneg_left h1 hA
    _ = A * Real.exp (2 * C0) * s1 n ^ 2 := by rw [he]; ring

lemma site_index_facts {n M N m j n0 : ℕ} {a0 : ℝ} (hn16 : 16 ≤ n) (hnN : n ≤ N) (hM : M = n / 4)
    (hn1b : 2 * n0 + 2 ≤ n) (h4a : 4 * a0 ≤ (n : ℝ)) (hm1 : 1 ≤ m) (hmM : m ≤ M)
    (hj : (j : ℝ) = n + m ∨ (j : ℝ) = n - m) :
    2 ≤ j ∧ j ≤ 2 * N ∧ n0 < j ∧ 2 * a0 ≤ (j : ℝ) ∧ 2 * (j : ℝ) ≤ 3 * N ∧ |(j : ℝ) - n| ≤ n / 2 ∧
      (n < j ∨ j < n) := by
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmr2 : 4 * (m : ℝ) ≤ n := by
    have : 4 * m ≤ n := by omega
    exact_mod_cast this
  have hnNr : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hj3 : 3 * (n : ℝ) / 4 ≤ j ∧ (j : ℝ) ≤ 5 * n / 4 := by
    rcases hj with h | h <;> rw [h] <;> constructor <;> linarith
  have hn16r : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hjr2 : (2 : ℝ) ≤ j := by linarith [hj3.1]
  have hjN : (j : ℝ) ≤ 2 * N := by linarith [hj3.2]
  refine ⟨by exact_mod_cast hjr2, by exact_mod_cast hjN, ?_, by linarith [hj3.1], by linarith [hj3.2], ?_, ?_⟩
  · have : (2 * (n0 : ℝ) + 2) ≤ n := by exact_mod_cast hn1b
    have : (n0 : ℝ) < j := by linarith [hj3.1]
    exact_mod_cast this
  · rw [abs_le]; constructor <;> linarith [hj3.1, hj3.2]
  · rcases hj with h | h
    · left
      have : (n : ℝ) < j := by rw [h]; linarith
      exact_mod_cast this
    · right
      have : (j : ℝ) < n := by rw [h]; linarith
      exact_mod_cast this

theorem xiDet_cell_pair : ∃ νs : ℝ, 0 < νs ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs → Km P.ν0 ≤ P.Kδ →
    2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce : ℝ, ∃ (C : ℝ) (n1 : ℕ) (c1 : ℝ), 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < coshm1 P c k ∧ eta P c k < 1 / 4 ∧ 0 ≤ epsPrime P c k ∧ epsPrime P c k ≤ 1 / 8) →
      (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
        eta P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → eta P c k ^ 2 ≤ lam c) →
      ∀ (n : ℕ) (x : ℝ), n1 ≤ n → n ≤ Nsplit P.toCutoffParams c →
        chiTilde P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTilde P.toCutoffParams c ((n : ℝ) + 1 / 2) →
      |∑ m ∈ Finset.Icc 1 (n / 4), (XiDet P c (n + m) x + XiDet P c (n - m) x)| ≤
        C * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹) := by
  obtain ⟨a0, ha0, νs0, hνs0, Km, hI⟩ := e7_interp
  have hk := kTip_pos
  refine ⟨min νs0 (kTip / 10), lt_min hνs0 (by positivity), Km, fun P hνs hK hCI Ce => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hνs.trans (min_le_right _ _)
  have hν0 := P.ν0_pos
  obtain ⟨C0, hC0, hP⟩ := hI P.toCutoffParams (hνs.trans (min_le_left _ _))
  obtain ⟨Cθ, c1I, hCθ, hc1I, hcI⟩ := hP P rfl hK hCI
  clear hI hP
  obtain ⟨ρg, Mg, c1g, hρg, hρgξ, hMg, hc1g, hgam⟩ := gamma_sites P.toCutoffParams hν
  obtain ⟨Wb, c1w, hWb, hc1w, hwb⟩ := eps_le_spacing P hν
  obtain ⟨Bs, c1b, hBs, hc1b, hb⟩ := scale_s1_le P.toCutoffParams hν
  obtain ⟨E, B, Lc, c1sd, hE, hB, hLc, hc1sd, hsd⟩ := xiDet_site_data P hν (Ce := Ce)
  obtain ⟨ρd, Cd, c1d, hρd, hρdξ, hCd, hc1d, hdr⟩ := driftRem_sum P E B 1 hE hB one_pos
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
  refine ⟨C1 * Bs * (Wb + 7 * Jc') + Cd, max ⌈n1a⌉₊ (max (2 * P.n0 + 2) (max ⌈4 * a0⌉₊ 16)),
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
  have hwn : w n / s1 n ^ 2 ≤ Wb := by
    have h := hwb c hcw hE1 s s1 s2 s3 (max C0 Mg) hS' hs n hn2' hnN2
    have hn' : (n : ℝ) ≤ Nsplit P.toCutoffParams c := hnNr
    rw [hwe n hnn0 h2a0 hnN, div_le_iff₀ (by have := hS'.pos n (by linarith); positivity)]
    exact h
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
  have hmain := hpair P hc0 s s1 s2 s3 w w1 w2 γ (fun _ => Jc) hS' hW' n M x Wb hnr hM1 hMn hcellL hcellR hwn
    (le_max_left _ _) hγn (fun m _ => hJc0) hper hγlip
  -- the drift remainders
  have hdrift := hdr c hcd n M x hxd (by
      have : (M : ℝ) ≤ N := by exact_mod_cast hMN
      linarith) (by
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
  have hr0 : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hn0r _
  have hsum : ∑ m ∈ Finset.Icc 1 M, (fun _ : ℕ => Jc) m / (m : ℝ) ≤ 7 * Jc' := by
    have h1 : ∑ m ∈ Finset.Icc 1 M, (fun _ : ℕ => Jc) m / (m : ℝ) = Jc * ∑ m ∈ Finset.Icc 1 M, 1 / (m : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_; ring
    rw [h1]
    have h2 := UpperE6.harm_le' M
    have h3 := Jc_bound hc1 (by exact_mod_cast hN1) hM1 hMN hNc
    calc Jc * ∑ m ∈ Finset.Icc 1 M, 1 / (m : ℝ) ≤ Jc * (1 + Real.log M) := mul_le_mul_of_nonneg_left h2 hJc0
      _ = Jc' * ((c⁻¹ * Real.log c + 1 / (N : ℝ) ^ 2) * (1 + Real.log M)) := by rw [hJc]; ring
      _ ≤ Jc' * 7 := mul_le_mul_of_nonneg_left h3 hJc'0
      _ = _ := by ring
  have hsum0 : 0 ≤ ∑ m ∈ Finset.Icc 1 M, (fun _ : ℕ => Jc) m / (m : ℝ) :=
    Finset.sum_nonneg fun m _ => div_nonneg hJc0 (by positivity)
  have hs1p := hS'.pos n (by linarith)
  set r : ℝ := (n : ℝ) ^ (-(1 / 3) : ℝ) with hr
  have h13 : C1 * lam c * s1 n * Wb + C1 * lam c * s1 n * ∑ m ∈ Finset.Icc 1 M, (fun _ : ℕ => Jc) m / (m : ℝ) ≤
      C1 * lam c * (Bs * r) * (Wb + 7 * Jc') := by
    have e : C1 * lam c * s1 n * Wb + C1 * lam c * s1 n * ∑ m ∈ Finset.Icc 1 M, (fun _ : ℕ => Jc) m / (m : ℝ) =
        C1 * lam c * s1 n * (Wb + ∑ m ∈ Finset.Icc 1 M, (fun _ : ℕ => Jc) m / (m : ℝ)) := by ring
    rw [e]
    refine mul_le_mul (mul_le_mul_of_nonneg_left hs1n (by positivity)) (by linarith) (by linarith) (by positivity)
  have hcinv : Cd / c = Cd * c⁻¹ := div_eq_mul_inv _ _
  have hex : 0 ≤ C1 * Bs * (Wb + 7 * Jc') * c⁻¹ + Cd * (lam c * r) := by positivity
  calc |∑ m ∈ Finset.Icc 1 (n / 4), (XiDet P c (n + m) x + XiDet P c (n - m) x)|
      ≤ _ := hmain
    _ ≤ C1 * lam c * (Bs * r) * (Wb + 7 * Jc') + Cd / c := by linarith
    _ ≤ (C1 * Bs * (Wb + 7 * Jc') + Cd) * (lam c * r + c⁻¹) := by
        have : (C1 * Bs * (Wb + 7 * Jc') + Cd) * (lam c * r + c⁻¹) =
            C1 * lam c * (Bs * r) * (Wb + 7 * Jc') + Cd / c +
              (C1 * Bs * (Wb + 7 * Jc') * c⁻¹ + Cd * (lam c * r)) := by rw [hcinv]; ring
        rw [this]; linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_cell_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_cell_pair

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

lemma cell_site_neOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ (n j : ℕ) (x : ℝ), 2 ≤ n → 2 ≤ j → (j : ℝ) ≤ 2 * Nsplit P c → (n : ℝ) + 1 / 2 ≤ 2 * Nsplit P c →
      (n < j ∨ j < n) → chiTildeOf D P c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTildeOf D P c ((n : ℝ) + 1 / 2) →
      x ≠ chiTildeOf D P c (j : ℝ) := by
  obtain ⟨Lg, c1l, hLg, hc1l, hgap⟩ := chiTilde_gapOf D P hν
  refine ⟨c1l, hc1l, fun c hc n j x hn hj hjN hnN hnj hxL hxR hxe => ?_⟩
  have hc0 : 0 < c := by linarith
  have hlam := lam_pos7 hc0
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  rcases hnj with h | h
  · have hjn : (n : ℝ) + 1 ≤ j := by exact_mod_cast h
    have := hgap c hc ((n : ℝ) + 1 / 2) (j : ℝ) (by linarith) (by linarith) hjN
    have hpos : 0 < lam c * ((j : ℝ) - ((n : ℝ) + 1 / 2)) := mul_pos hlam (by linarith)
    have hLg' : 0 < Lg * (j : ℝ) ^ (1 / 3 : ℝ) := mul_pos hLg (Real.rpow_pos_of_pos (by linarith) _)
    have : 0 < chiTildeOf D P c (j : ℝ) - chiTildeOf D P c ((n : ℝ) + 1 / 2) := by
      by_contra hneg
      push Not at hneg
      nlinarith only [this, hpos, hLg', hneg, mul_nonneg hLg'.le (neg_nonneg.2 hneg)]
    linarith
  · have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast h
    have := hgap c hc (j : ℝ) ((n : ℝ) - 1 / 2) (by linarith) (by linarith) (by linarith)
    have hpos : 0 < lam c * (((n : ℝ) - 1 / 2) - j) := mul_pos hlam (by linarith)
    have hLg' : 0 < Lg * ((n : ℝ) - 1 / 2) ^ (1 / 3 : ℝ) :=
      mul_pos hLg (Real.rpow_pos_of_pos (by linarith) _)
    have : 0 < chiTildeOf D P c ((n : ℝ) - 1 / 2) - chiTildeOf D P c (j : ℝ) := by
      by_contra hneg
      push Not at hneg
      nlinarith only [this, hpos, hLg', hneg, mul_nonneg hLg'.le (neg_nonneg.2 hneg)]
    linarith


lemma tauHat_sub_neOf (D : OuterTipDatum) (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x y : ℝ,
    x ∈ Icc xiStar (xiStar + 1) → y ∈ Icc xiStar (xiStar + 1) → x ≠ y → tauHatOf D P c x - tauHatOf D P c y ≠ 0 := by
  obtain ⟨ρt, c1t, hρt, hρtξ, hc1t, htau⟩ := tauHat_sub_geOf D P
  refine ⟨c1t, hc1t, fun c hc x y hx hy hxy h0 => ?_⟩
  have := htau c hc x ⟨by linarith [hx.1], by linarith [hx.2]⟩ y ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rw [h0, abs_zero] at this
  have h1 : |x - y| ≤ 0 := by linarith
  exact hxy (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _))))




/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem xiDet_cell_pairOf (D : UpperDatum) : ∃ νs : ℝ, 0 < νs ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs → Km P.ν0 ≤ P.Kδ →
    2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce : ℝ, ∃ (C : ℝ) (n1 : ℕ) (c1 : ℝ), 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      (∀ k : ℕ, 2 ≤ k → 0 < coshm1Of D P c k ∧ etaOf D P c k < 1 / 4 ∧ 0 ≤ epsPrimeOf D P c k ∧ epsPrimeOf D P c k ≤ 1 / 8) →
      (∀ k : ℕ, P.n0 < k → k ≤ 2 * Nsplit P.toCutoffParams c →
        etaOf D P c k ^ 2 ≤ Ce * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → etaOf D P c k ^ 2 ≤ lam c) →
      ∀ (n : ℕ) (x : ℝ), n1 ≤ n → n ≤ Nsplit P.toCutoffParams c →
        chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) + 1 / 2) →
      |∑ m ∈ Finset.Icc 1 (n / 4), (XiDetOf D P c (n + m) x + XiDetOf D P c (n - m) x)| ≤
        C * (lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) + c⁻¹) := by
  obtain ⟨a0, ha0, νs0, hνs0, Km, hI⟩ := e7_interpOf D
  have hk := kTip_pos
  refine ⟨min νs0 (kTip / 10), lt_min hνs0 (by positivity), Km, fun P hνs hK hCI Ce => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hνs.trans (min_le_right _ _)
  have hν0 := P.ν0_pos
  obtain ⟨C0, hC0, hP⟩ := hI P.toCutoffParams (hνs.trans (min_le_left _ _))
  obtain ⟨Cθ, c1I, hCθ, hc1I, hcI⟩ := hP P rfl hK hCI
  clear hI hP
  obtain ⟨ρg, Mg, c1g, hρg, hρgξ, hMg, hc1g, hgam⟩ := gamma_sitesOf D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨Wb, c1w, hWb, hc1w, hwb⟩ := eps_le_spacingOf D P hν
  obtain ⟨Bs, c1b, hBs, hc1b, hb⟩ := scale_s1_leOf D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨E, B, Lc, c1sd, hE, hB, hLc, hc1sd, hsd⟩ := xiDet_site_dataOf D P hν (Ce := Ce)
  obtain ⟨ρd, Cd, c1d, hρd, hρdξ, hCd, hc1d, hdr⟩ := driftRem_sumOf D P E B 1 hE hB one_pos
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
  refine ⟨C1 * Bs * (Wb + 7 * Jc') + Cd, max ⌈n1a⌉₊ (max (2 * P.n0 + 2) (max ⌈4 * a0⌉₊ 16)),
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
  have hwn : w n / s1 n ^ 2 ≤ Wb := by
    have h := hwb c hcw hE1 s s1 s2 s3 (max C0 Mg) hS' hs n hn2' hnN2
    have hn' : (n : ℝ) ≤ Nsplit P.toCutoffParams c := hnNr
    rw [hwe n hnn0 h2a0 hnN, div_le_iff₀ (by have := hS'.pos n (by linarith); positivity)]
    exact h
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
  have hmain := hpair P hc0 s s1 s2 s3 w w1 w2 γ (fun _ => Jc) hS' hW' n M x Wb hnr hM1 hMn hcellL hcellR hwn
    (le_max_left _ _) hγn (fun m _ => hJc0) hper hγlip
  -- the drift remainders
  have hdrift := hdr c hcd n M x hxd (by
      have : (M : ℝ) ≤ N := by exact_mod_cast hMN
      linarith) (by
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
  have hr0 : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hn0r _
  have hsum : ∑ m ∈ Finset.Icc 1 M, (fun _ : ℕ => Jc) m / (m : ℝ) ≤ 7 * Jc' := by
    have h1 : ∑ m ∈ Finset.Icc 1 M, (fun _ : ℕ => Jc) m / (m : ℝ) = Jc * ∑ m ∈ Finset.Icc 1 M, 1 / (m : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_; ring
    rw [h1]
    have h2 := UpperE6.harm_le' M
    have h3 := Jc_bound hc1 (by exact_mod_cast hN1) hM1 hMN hNc
    calc Jc * ∑ m ∈ Finset.Icc 1 M, 1 / (m : ℝ) ≤ Jc * (1 + Real.log M) := mul_le_mul_of_nonneg_left h2 hJc0
      _ = Jc' * ((c⁻¹ * Real.log c + 1 / (N : ℝ) ^ 2) * (1 + Real.log M)) := by rw [hJc]; ring
      _ ≤ Jc' * 7 := mul_le_mul_of_nonneg_left h3 hJc'0
      _ = _ := by ring
  have hsum0 : 0 ≤ ∑ m ∈ Finset.Icc 1 M, (fun _ : ℕ => Jc) m / (m : ℝ) :=
    Finset.sum_nonneg fun m _ => div_nonneg hJc0 (by positivity)
  have hs1p := hS'.pos n (by linarith)
  set r : ℝ := (n : ℝ) ^ (-(1 / 3) : ℝ) with hr
  have h13 : C1 * lam c * s1 n * Wb + C1 * lam c * s1 n * ∑ m ∈ Finset.Icc 1 M, (fun _ : ℕ => Jc) m / (m : ℝ) ≤
      C1 * lam c * (Bs * r) * (Wb + 7 * Jc') := by
    have e : C1 * lam c * s1 n * Wb + C1 * lam c * s1 n * ∑ m ∈ Finset.Icc 1 M, (fun _ : ℕ => Jc) m / (m : ℝ) =
        C1 * lam c * s1 n * (Wb + ∑ m ∈ Finset.Icc 1 M, (fun _ : ℕ => Jc) m / (m : ℝ)) := by ring
    rw [e]
    refine mul_le_mul (mul_le_mul_of_nonneg_left hs1n (by positivity)) (by linarith) (by linarith) (by positivity)
  have hcinv : Cd / c = Cd * c⁻¹ := div_eq_mul_inv _ _
  have hex : 0 ≤ C1 * Bs * (Wb + 7 * Jc') * c⁻¹ + Cd * (lam c * r) := by positivity
  calc |∑ m ∈ Finset.Icc 1 (n / 4), (XiDetOf D P c (n + m) x + XiDetOf D P c (n - m) x)|
      ≤ _ := hmain
    _ ≤ C1 * lam c * (Bs * r) * (Wb + 7 * Jc') + Cd / c := by linarith
    _ ≤ (C1 * Bs * (Wb + 7 * Jc') + Cd) * (lam c * r + c⁻¹) := by
        have : (C1 * Bs * (Wb + 7 * Jc') + Cd) * (lam c * r + c⁻¹) =
            C1 * lam c * (Bs * r) * (Wb + 7 * Jc') + Cd / c +
              (C1 * Bs * (Wb + 7 * Jc') * c⁻¹ + Cd * (lam c * r)) := by rw [hcinv]; ring
        rw [this]; linarith


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_cell_pairOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_cell_pairOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
