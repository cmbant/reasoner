module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7DiffCell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7SigmaCell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TipArg

/-!
# FIVE-U package E7, part 59: the cell bound in the `σ̂`-variable (cell-to-`x` bookkeeping, step (c-rest))

With `r = 1 + |σ̂(x)|` and `x` in the cell of site `n`: `r ≥ m₀ n^{2/3}` (`onePlusSigma_ge`, `σ̂(χ̃_{n-1}) = |a_{n-1}|/κ`),
`x - ξ_* ≤ 4 λ (σ̂(x) + 1/κ)` (`x_sub_xiStar_le`), `σ̂(x) ≤ C n^{2/3}` (`sigmaHat_cell_le`), `λ³ n^{1/3} ≤ B c^{-5/3}`
(`lam3_n13_le`), `c⁻¹(1+log c)² ≤ C λ` (`mis_le_lam`).  Hence (`xiDet_diff_sigma`)
`|Ξ(x) - Ξ(ξ_*)| ≤ |Ξ_n(x)| + A λ² r^{1/2} + B c^{-5/3} r`.  Class: proved.
-/

@[expose] public section

open Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.Special

theorem mis_le_lam : ∃ C c1 : ℝ, 0 < C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    c⁻¹ * (1 + Real.log c) ^ 2 ≤ C * lam c := by
  have hk := kTip_pos
  refine ⟨7 ^ 2 * kTip ^ (2 / 3 : ℝ) + 1, 1, by positivity, le_rfl, fun c hc => ?_⟩
  have hc0 : 0 < c := by linarith
  have hl0 := lam_pos7 hc0
  have hcube := UpperE6.lam_cube hc0
  have hlog : Real.log c ≤ 6 * c ^ (1 / 6 : ℝ) := by
    have := Real.log_le_rpow_div hc0.le (by norm_num : (0 : ℝ) < 1 / 6)
    have e : c ^ (1 / 6 : ℝ) / (1 / 6) = 6 * c ^ (1 / 6 : ℝ) := by ring
    rwa [e] at this
  have hc16 : 1 ≤ c ^ (1 / 6 : ℝ) := Real.one_le_rpow hc (by norm_num)
  have h7 : 1 + Real.log c ≤ 7 * c ^ (1 / 6 : ℝ) := by linarith
  have h0 : 0 ≤ 1 + Real.log c := by
    have : 0 ≤ Real.log c := Real.log_nonneg hc
    linarith
  have h6 : (c ^ (1 / 6 : ℝ)) ^ 6 = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  set R : ℝ := 7 ^ 2 * kTip ^ (2 / 3 : ℝ) + 1 with hR
  -- compare cubes: (c⁻¹ (1+log c)²)³ ≤ (R λ)³
  have hR0 : 0 < R := by positivity
  have h3 : (c⁻¹ * (1 + Real.log c) ^ 2) ^ 3 ≤ (R * lam c) ^ 3 := by
    have e1 : (R * lam c) ^ 3 = R ^ 3 * lam c ^ 3 := by ring
    have hRk : (7 : ℝ) ^ 6 * kTip ^ 2 ≤ R ^ 3 := by
      have h1 : (kTip ^ (2 / 3 : ℝ)) ^ 3 = kTip ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le]; norm_num
      have h2 : 7 ^ 2 * kTip ^ (2 / 3 : ℝ) ≤ R := by rw [hR]; linarith
      have h3 := pow_le_pow_left₀ (by positivity) h2 3
      calc (7 : ℝ) ^ 6 * kTip ^ 2 = (7 ^ 2 * kTip ^ (2 / 3 : ℝ)) ^ 3 := by rw [mul_pow, h1]; ring
        _ ≤ R ^ 3 := h3
    have hl3 : lam c ^ 3 = 1 / (kTip * c) ^ 2 := by field_simp; linarith [hcube]
    have hlhs : (c⁻¹ * (1 + Real.log c) ^ 2) ^ 3 ≤ (c⁻¹) ^ 3 * (7 ^ 6 * c) := by
      have : (1 + Real.log c) ^ 6 ≤ (7 * c ^ (1 / 6 : ℝ)) ^ 6 := pow_le_pow_left₀ h0 h7 6
      have e : (7 * c ^ (1 / 6 : ℝ)) ^ 6 = 7 ^ 6 * c := by rw [mul_pow, h6]
      calc (c⁻¹ * (1 + Real.log c) ^ 2) ^ 3 = (c⁻¹) ^ 3 * (1 + Real.log c) ^ 6 := by ring
        _ ≤ (c⁻¹) ^ 3 * (7 ^ 6 * c) := by rw [← e]; exact mul_le_mul_of_nonneg_left this (by positivity)
    refine hlhs.trans ?_
    rw [e1, hl3]
    have : (c⁻¹) ^ 3 * (7 ^ 6 * c) = 7 ^ 6 * kTip ^ 2 * (1 / (kTip * c) ^ 2) := by
      field_simp
    rw [this]
    have h76 : (7 : ℝ) ^ 6 * kTip ^ 2 * (1 / (kTip * c) ^ 2) ≤ R ^ 3 * (1 / (kTip * c) ^ 2) := by
      have : 0 ≤ 1 / (kTip * c) ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_right hRk this
    exact h76
  exact le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity) h3

theorem lam3_n13_le : ∃ B : ℝ, 0 < B ∧ ∀ c : ℝ, 1 ≤ c → ∀ y : ℝ, 0 ≤ y → y ≤ kTip * c →
    lam c ^ 3 * y ^ (1 / 3 : ℝ) ≤ B * c ^ (-(5 / 3) : ℝ) := by
  have hk := kTip_pos
  set Q : ℝ := (kTip ^ 5)⁻¹ with hQ
  have hQ0 : 0 < Q := by positivity
  refine ⟨Q ^ (1 / 3 : ℝ) + 1, by positivity, fun c hc y hy hyc => ?_⟩
  have hc0 : 0 < c := by linarith
  have hl0 := lam_pos7 hc0
  have hcube := UpperE6.lam_cube hc0
  have hl3 : lam c ^ 3 = 1 / (kTip * c) ^ 2 := by field_simp; linarith [hcube]
  have hy13 : 0 ≤ y ^ (1 / 3 : ℝ) := Real.rpow_nonneg hy _
  have hy3 : (y ^ (1 / 3 : ℝ)) ^ 3 = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  have hc3 : (c ^ (-(5 / 3) : ℝ)) ^ 3 = (c ^ 5)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_natCast c 5, ← Real.rpow_neg hc0.le]; norm_num
  have hQ3 : (Q ^ (1 / 3 : ℝ)) ^ 3 = Q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]; norm_num
  have hB3 : Q ≤ (Q ^ (1 / 3 : ℝ) + 1) ^ 3 := by
    have h0 : 0 ≤ Q ^ (1 / 3 : ℝ) := Real.rpow_nonneg hQ0.le _
    nlinarith only [h0, hQ3, sq_nonneg (Q ^ (1 / 3 : ℝ)), mul_nonneg h0 (sq_nonneg (Q ^ (1 / 3 : ℝ)))]
  have hcp : 0 ≤ c ^ (-(5 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
  have h3 : (lam c ^ 3 * y ^ (1 / 3 : ℝ)) ^ 3 ≤ ((Q ^ (1 / 3 : ℝ) + 1) * c ^ (-(5 / 3) : ℝ)) ^ 3 := by
    rw [mul_pow, mul_pow, hc3, hy3]
    have e1 : (lam c ^ 3) ^ 3 = 1 / (kTip * c) ^ 6 := by rw [hl3]; field_simp
    rw [e1]
    have : 1 / (kTip * c) ^ 6 * y ≤ Q * (c ^ 5)⁻¹ := by
      have h1 : 1 / (kTip * c) ^ 6 * y ≤ 1 / (kTip * c) ^ 6 * (kTip * c) :=
        mul_le_mul_of_nonneg_left hyc (by positivity)
      have h2 : 1 / (kTip * c) ^ 6 * (kTip * c) = Q * (c ^ 5)⁻¹ := by rw [hQ]; field_simp
      linarith
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_right hB3 (by positivity)
  exact le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity) h3

/-- The relation `1 + |σ̂(x)| ≥ m₀ n^{2/3}` on the `x`-cell of site `n`. -/
theorem onePlusSigma_ge (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ m0 : ℝ, 0 < m0 ∧ m0 ≤ 1 / 2 ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ (n : ℕ) (x : ℝ), 2 ≤ n → n ≤ Nsplit P c →
      (2 < n → chiTilde P c ((n : ℝ) - 1 / 2) ≤ x) → x ≤ chiTilde P c ((n : ℝ) + 1 / 2) →
      m0 * (n : ℝ) ^ (2 / 3 : ℝ) ≤ 1 + |sigmaHat P c x| := by
  have hκ := kappaComb_pos
  obtain ⟨c1u, hc1u, hU⟩ := uSite_eq_chart P hν
  obtain ⟨ρ, c1m, hρ, hρξ, hc1m, hmono⟩ := sigmaHat_le_iff P
  obtain ⟨Lg, c1l, hLg, hc1l, hgap⟩ := chiTilde_gap P hν
  obtain ⟨Bt, Kw, hBt, hKw, c1T, hc1T, htd⟩ := tilde_derivs P hν
  refine ⟨min (1 / 2) (5 / (4 * kappaComb)), lt_min (by norm_num) (by positivity), min_le_left _ _,
    max (max c1u c1m) (max c1l c1T), le_trans hc1u ((le_max_left _ _).trans (le_max_left _ _)), fun c hc n x hn hnN hxL' hxR => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcu, hcm⟩, hcl, hcT⟩ := hc
  have hc1 : 1 ≤ c := le_trans hc1u hcu
  have hc0 : 0 < c := by linarith
  have hl0 := lam_pos7 hc0
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnr : (n : ℝ) ≤ Nsplit P c := by exact_mod_cast hnN
  have hn0 : (0 : ℝ) < n := by linarith
  have hm0 : min (1 / 2) (5 / (4 * kappaComb)) ≤ 1 / 2 := min_le_left _ _
  have hm1 : 0 < min (1 / 2) (5 / (4 * kappaComb)) := lt_min (by norm_num) (by positivity)
  by_cases h2 : n = 2
  · subst h2
    have hp : ((2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
      have : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      simpa using this
    have := abs_nonneg (sigmaHat P c x)
    have hp0 : 0 ≤ ((2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by positivity) _
    nlinarith only [hp, hm0, hm1, hp0, this]
  · have hn3 : 3 ≤ n := by omega
    have hxL := hxL' (by omega)
    obtain ⟨t1, t2, t3, hCh, hbd, hk'⟩ := htd c hcT
    have hN1' : (1 : ℝ) ≤ Nsplit P c := by linarith
    have hKc : 0 < Kw / c := by positivity
    have hn1 : (2 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      linarith
    obtain ⟨hA1, hA2, -, -⟩ := hk' ((n : ℝ) - 1) (by linarith) (by linarith)
    obtain ⟨hB1, hB2, -, -⟩ := hk' ((n : ℝ) - 1 / 2) (by linarith) (by linarith)
    obtain ⟨-, hC2', -, -⟩ := hk' ((n : ℝ) + 1 / 2) (by linarith) (by linarith)
    have hg := hgap c hcl ((n : ℝ) - 1) ((n : ℝ) - 1 / 2) (by linarith) (by linarith) (by linarith)
    have hpos : 0 < Lg * ((n : ℝ) - 1 / 2) ^ (1 / 3 : ℝ) := mul_pos hLg (Real.rpow_pos_of_pos (by linarith) _)
    have hle : chiTilde P c ((n : ℝ) - 1) ≤ chiTilde P c ((n : ℝ) - 1 / 2) := by
      by_contra hneg
      push Not at hneg
      nlinarith only [hg, hneg, hpos, mul_pos hl0 (by norm_num : (0 : ℝ) < 1 / 2), mul_nonneg hl0.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hxs : chiTilde P c ((n : ℝ) - 1) ≤ x := hle.trans hxL
    have hxw : x ∈ Set.Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith [hρ], by linarith [hxR]⟩
    have hyw : chiTilde P c ((n : ℝ) - 1) ∈ Set.Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith [hρ], by linarith⟩
    have hmo := (hmono c hcm _ hyw x hxw).1 hxs
    have hch := hU c hcu (n - 1) (by omega) (by omega)
    have hcast : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hab := airyZero_abs_bounds (n := n - 1) (by omega)
    have hu : uSite P c (n - 1) = airyZero (n - 1) := by
      unfold uSite; simp only [show n - 1 ≤ Nsplit P c by omega, ↓reduceIte]
    rw [hu, hcast] at hch
    rw [hcast] at hab
    have hk1 : 2.5 * ((n : ℝ) - 1) ^ (2 / 3 : ℝ) ≤ kappaComb * sigmaHat P c x := by
      have := mul_le_mul_of_nonneg_left hmo hκ.le
      have hh : -(airyZero (n - 1)) = kappaComb * sigmaHat P c (chiTilde P c ((n : ℝ) - 1)) := by linarith
      linarith [hab.1, hh]
    have hp : (n : ℝ) ^ (2 / 3 : ℝ) / 2 ≤ ((n : ℝ) - 1) ^ (2 / 3 : ℝ) := by
      have h1 : ((n : ℝ) / 2) ^ (2 / 3 : ℝ) ≤ ((n : ℝ) - 1) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have h2 : (n : ℝ) ^ (2 / 3 : ℝ) / 2 ≤ ((n : ℝ) / 2) ^ (2 / 3 : ℝ) := by
        rw [Real.div_rpow hn0.le (by norm_num)]
        have : (2 : ℝ) ≤ 2 ^ (2 / 3 : ℝ) → False := fun h => by
          have : (2 : ℝ) ^ (2 / 3 : ℝ) < 2 ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
          simp at this; linarith
        have h3 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
          have : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          simpa using this
        have hn23 : 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hn0.le _
        have h4 : 1 / 2 ≤ 1 / (2 : ℝ) ^ (2 / 3 : ℝ) := by
          apply one_div_le_one_div_of_le (by positivity) h3
        calc (n : ℝ) ^ (2 / 3 : ℝ) / 2 = (n : ℝ) ^ (2 / 3 : ℝ) * (1 / 2) := by ring
          _ ≤ (n : ℝ) ^ (2 / 3 : ℝ) * (1 / (2 : ℝ) ^ (2 / 3 : ℝ)) := mul_le_mul_of_nonneg_left h4 hn23
          _ = _ := by ring
      exact h2.trans h1
    have hn23 : 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hn0.le _
    have hs0 : sigmaHat P c x ≤ |sigmaHat P c x| := le_abs_self _
    have hmin : min (1 / 2) (5 / (4 * kappaComb)) ≤ 5 / (4 * kappaComb) := min_le_right _ _
    have hkk : 5 / 4 * (n : ℝ) ^ (2 / 3 : ℝ) ≤ kappaComb * sigmaHat P c x := by linarith
    have hsig : 5 / (4 * kappaComb) * (n : ℝ) ^ (2 / 3 : ℝ) ≤ sigmaHat P c x := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith only [hkk]
    have := mul_le_mul_of_nonneg_right hmin hn23
    linarith only [this, hsig, hs0]

/-- `x - ξ_* ≤ 4 λ (σ̂(x) - σ̂(ξ_*))` for `ξ_* ≤ x`. -/
theorem x_sub_xiStar_le (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar ≤ x → x ≤ xiStar + 1 →
    x - xiStar ≤ 4 * lam c * (sigmaHat P c x - sigmaHat P c xiStar) := by
  obtain ⟨ρ, c1m, hρ, hρξ, hc1m, hmono⟩ := sigmaHat_le_iff P
  obtain ⟨ρ2, c12, hρ2, hρ2ξ, hc12, hge⟩ := tauHat_sub_ge P
  refine ⟨max c1m c12, le_trans hc1m (le_max_left _ _), fun c hc x hx1 hx2 => ?_⟩
  have hc0 : 0 < c := by linarith [le_max_right c1m c12, hc12]
  have hl0 := lam_pos7 hc0
  have hxw : x ∈ Set.Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith, by linarith⟩
  have hxw2 : x ∈ Set.Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith, by linarith⟩
  have hsw : xiStar ∈ Set.Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith, by linarith⟩
  have hsw2 : xiStar ∈ Set.Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith, by linarith⟩
  have hm := (hmono c ((le_max_left _ _).trans hc) _ hsw x hxw).1 hx1
  have h4 := hge c ((le_max_right _ _).trans hc) x hxw2 xiStar hsw2
  have ht : tauHat P c xiStar ≤ tauHat P c x := by
    unfold sigmaHat at hm
    exact (div_le_div_iff_of_pos_right hl0).1 hm
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h4
  unfold sigmaHat
  have : 4 * lam c * (tauHat P c x / lam c - tauHat P c xiStar / lam c) = 4 * (tauHat P c x - tauHat P c xiStar) := by
    field_simp
  rw [this]
  linarith

/-- `σ̂ ≤ C n^{2/3}` on `[ξ_*, χ̃_{n+1/2}]` (cell 1 merged into the cell of site 2). -/
theorem sigmaHat_le_cell' (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ (n : ℕ) (x : ℝ), 2 ≤ n → n ≤ Nsplit P c → xiStar ≤ x → x ≤ chiTilde P c ((n : ℝ) + 1 / 2) →
      sigmaHat P c x ≤ C * (n : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨Cs, c1s, hCs, hc1s, hcell⟩ := sigmaHat_cell_le P hν
  obtain ⟨ρ, c1m, hρ, hρξ, hc1m, hmono⟩ := sigmaHat_le_iff P
  obtain ⟨Lg, c1l, hLg, hc1l, hgap⟩ := chiTilde_gap P hν
  obtain ⟨Bt, Kw, hBt, hKw, c1T, hc1T, htd⟩ := tilde_derivs P hν
  refine ⟨Cs, max (max c1s c1m) (max c1l c1T), hCs, le_trans hc1s ((le_max_left _ _).trans (le_max_left _ _)),
    fun c hc n x hn hnN hx0 hxR => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcs, hcm⟩, hcl, hcT⟩ := hc
  have hc0 : 0 < c := by linarith [le_trans hc1s hcs, hc1s]
  have hl0 := lam_pos7 hc0
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnr : (n : ℝ) ≤ Nsplit P c := by exact_mod_cast hnN
  obtain ⟨t1, t2, t3, hCh, hbd, hk'⟩ := htd c hcT
  have hN1' : (1 : ℝ) ≤ Nsplit P c := by linarith
  have hKc : 0 < Kw / c := by positivity
  obtain ⟨-, hR2, -, -⟩ := hk' ((n : ℝ) + 1 / 2) (by linarith) (by linarith)
  have hg := hgap c hcl ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) (by linarith) (by linarith) (by linarith)
  have hpos : 0 < Lg * ((n : ℝ) + 1 / 2) ^ (1 / 3 : ℝ) := mul_pos hLg (Real.rpow_pos_of_pos (by linarith) _)
  have hle : chiTilde P c ((n : ℝ) - 1 / 2) ≤ chiTilde P c ((n : ℝ) + 1 / 2) := by
    by_contra hneg
    push Not at hneg
    nlinarith only [hg, hneg, hpos, mul_pos hl0 (by norm_num : (0 : ℝ) < 1 / 2)]
  have hup := hcell c hcs n hn (by linarith) (chiTilde P c ((n : ℝ) + 1 / 2)) hle le_rfl
  obtain ⟨-, hR2', -, -⟩ := hk' ((n : ℝ) + 1 / 2) (by linarith) (by linarith)
  obtain ⟨hL2, -, -, -⟩ := hk' ((n : ℝ) + 1 / 2) (by linarith) (by linarith)
  have hxw : x ∈ Set.Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith, by linarith⟩
  have hyw : chiTilde P c ((n : ℝ) + 1 / 2) ∈ Set.Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith, by linarith⟩
  exact ((hmono c hcm x hxw _ hyw).1 hxR).trans hup


theorem xiDet_diff_sigma : ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs →
    Km P.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce : ℝ, ∃ A B c1 : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 1 ≤ c1 ∧
      ∀ c : ℝ, c1 ≤ c → HeightHyps P Ce c →
      ∀ (n : ℕ) (x : ℝ), 2 ≤ n → n ≤ Nsplit P.toCutoffParams c →
        xiStar ≤ x → (2 < n → chiTilde P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x) →
        x ≤ chiTilde P.toCutoffParams c ((n : ℝ) + 1 / 2) →
        |∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDet P c k x -
            ∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDet P c k xiStar| ≤
          |XiDet P c n x| + A * lam c ^ 2 * (1 + |sigmaHat P.toCutoffParams c x|) ^ (1 / 2 : ℝ) +
            B * c ^ (-(5 / 3) : ℝ) * (1 + |sigmaHat P.toCutoffParams c x|) := by
  obtain ⟨νs, hνs, hνs10, Km, hdiff⟩ := xiDet_diff_cell
  refine ⟨νs, hνs, hνs10, Km, fun P hP hK hCI Ce => ?_⟩
  have hk := kTip_pos
  have hκ := kappaComb_pos
  have hν : P.ν0 ≤ kTip / 10 := hP.trans hνs10
  obtain ⟨C0, c1d, hC0, hc1d, hd⟩ := hdiff P hP hK hCI Ce
  obtain ⟨Cm, c1m, hCm, hc1m, hmis⟩ := mis_le_lam
  obtain ⟨m0, hm0, hm0h, c1o, hc1o, hone⟩ := onePlusSigma_ge P.toCutoffParams hν
  obtain ⟨c1x, hc1x, hxs⟩ := x_sub_xiStar_le P.toCutoffParams
  obtain ⟨Cσ, c1σ, hCσ, hc1σ, hσ⟩ := sigmaHat_le_cell' P.toCutoffParams hν
  obtain ⟨Bq, hBq, hlam3⟩ := lam3_n13_le
  obtain ⟨c1a, hc1a, ha⟩ := airyArg_xiStar_le P.toCutoffParams
  obtain ⟨Bt, Kw, hBt, hKw, c1T0, hc1T0, htd⟩ := tilde_derivs P.toCutoffParams hν
  refine ⟨C0 * (1 / m0 + 4 * (Cσ / m0 + 1 / kappaComb) + Cm), C0 * (Bq / m0), max (max (max c1d c1m) (max c1o c1x)) (max (max c1σ c1a) c1T0),
    by positivity, by positivity, le_trans hc1d (le_trans (le_max_left _ _) ((le_max_left _ _).trans (le_max_left _ _))),
    fun c hc hH n x hn hnN hx0 hxL hxR => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcd, hcm⟩, hco, hcx⟩, ⟨hcσ, hca⟩, hcT⟩ := hc
  have hc1 : 1 ≤ c := le_trans hc1d hcd
  have hc0 : 0 < c := by linarith
  have hl0 := lam_pos7 hc0
  set N := Nsplit P.toCutoffParams c with hN
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnr : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hn0 : (0 : ℝ) < n := by linarith
  have hNle : (N : ℝ) ≤ P.ν0 * c := Nat.floor_le (by have := P.ν0_pos; positivity)
  have hnK : (n : ℝ) ≤ kTip * c := by nlinarith only [hNle, hnr, hν, hc0, P.ν0_pos]
  have hmain := hd c hcd hH n x hn hnN hx0 hxL hxR
  have hom := hone c hco n x hn hnN hxL hxR
  have hsig := hσ c hcσ n x hn hnN hx0 hxR
  -- the cell lies in [ξ*, ξ*+1]
  have hxw : xiStar ≤ x ∧ x ≤ xiStar + 1 := by
    obtain ⟨t1, t2, t3, hCh, hbd, hk'⟩ := htd c hcT
    have hKc : 0 < Kw / c := by positivity
    have hN1' : (1 : ℝ) ≤ N := by linarith
    obtain ⟨-, hR2, -, -⟩ := hk' ((n : ℝ) + 1 / 2) (by linarith) (by linarith)
    exact ⟨hx0, by linarith⟩
  set r : ℝ := 1 + |sigmaHat P.toCutoffParams c x| with hr
  have hr1 : 1 ≤ r := by have := abs_nonneg (sigmaHat P.toCutoffParams c x); linarith
  set rh : ℝ := r ^ (1 / 2 : ℝ) with hrh
  have hrh1 : 1 ≤ rh := Real.one_le_rpow hr1 (by norm_num)
  have hrh2 : rh ^ 2 = r := by
    rw [hrh, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hn13 : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hn0.le _
  have hn13sq : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hn23 : 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hn0.le _
  have hn23r : (n : ℝ) ^ (2 / 3 : ℝ) ≤ r / m0 := by rw [le_div_iff₀ hm0]; linarith [hom]
  have hn13r : (n : ℝ) ^ (1 / 3 : ℝ) ≤ rh / m0 := by
    have h1 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 ≤ (rh / m0) ^ 2 := by
      rw [hn13sq, div_pow, hrh2]
      calc (n : ℝ) ^ (2 / 3 : ℝ) ≤ r / m0 := hn23r
        _ ≤ r / m0 ^ 2 := by
          apply div_le_div_of_nonneg_left (by linarith) (by positivity)
          nlinarith only [hm0, hm0h]
    exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) h1
  have hnm : (n : ℝ) ^ (-(1 / 3) : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hn0]; norm_num
  have hnm0 : 0 ≤ (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg hn0.le _
  have hnm1 : (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hl2 : 0 ≤ lam c ^ 2 := by positivity
  -- q1
  have hq1 : lam c ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) ≤ lam c ^ 2 * (rh / m0) := mul_le_mul_of_nonneg_left hn13r hl2
  -- q2
  have hq2 : lam c ^ 3 * (n : ℝ) ≤ Bq * c ^ (-(5 / 3) : ℝ) * (r / m0) := by
    have h1 := hlam3 c hc1 (n : ℝ) hn0.le hnK
    have e : lam c ^ 3 * (n : ℝ) = (lam c ^ 3 * (n : ℝ) ^ (1 / 3 : ℝ)) * (n : ℝ) ^ (2 / 3 : ℝ) := by
      have : (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hn0]; norm_num
      conv_lhs => rw [this]
      ring
    rw [e]
    exact mul_le_mul h1 hn23r hn23 (by positivity)
  -- q3
  have hξ : -(1 / kappaComb) ≤ sigmaHat P.toCutoffParams c xiStar := by
    have h2 : -(1 : ℝ) ≤ kappaComb * sigmaHat P.toCutoffParams c xiStar := (abs_le.1 (ha c hca)).1
    have h3 : -(1 / kappaComb) = (-1) / kappaComb := by ring
    rw [h3, div_le_iff₀ hκ]; linarith
  have hx4 := hxs c hcx x hxw.1 hxw.2
  have hx5 : x - xiStar ≤ 4 * lam c * (Cσ * (n : ℝ) ^ (2 / 3 : ℝ) + 1 / kappaComb) := by
    refine hx4.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith
  have hq3 : lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) * (x - xiStar) ≤ lam c ^ 2 * rh * (4 * (Cσ / m0 + 1 / kappaComb)) := by
    have h1 : lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) * (x - xiStar) ≤
        lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) * (4 * lam c * (Cσ * (n : ℝ) ^ (2 / 3 : ℝ) + 1 / kappaComb)) :=
      mul_le_mul_of_nonneg_left hx5 (by positivity)
    have h2 : lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) * (4 * lam c * (Cσ * (n : ℝ) ^ (2 / 3 : ℝ) + 1 / kappaComb)) =
        4 * lam c ^ 2 * (Cσ * (n : ℝ) ^ (1 / 3 : ℝ) + (n : ℝ) ^ (-(1 / 3) : ℝ) * (1 / kappaComb)) := by
      rw [← hnm]; ring
    rw [h2] at h1
    refine h1.trans ?_
    have h3 : Cσ * (n : ℝ) ^ (1 / 3 : ℝ) + (n : ℝ) ^ (-(1 / 3) : ℝ) * (1 / kappaComb) ≤
        rh * (Cσ / m0 + 1 / kappaComb) := by
      have a1 : Cσ * (n : ℝ) ^ (1 / 3 : ℝ) ≤ Cσ * (rh / m0) := mul_le_mul_of_nonneg_left hn13r hCσ
      have a2 : (n : ℝ) ^ (-(1 / 3) : ℝ) * (1 / kappaComb) ≤ rh * (1 / kappaComb) :=
        mul_le_mul_of_nonneg_right (hnm1.trans hrh1) (by positivity)
      have : Cσ * (rh / m0) = rh * (Cσ / m0) := by ring
      nlinarith only [a1, a2, this]
    nlinarith only [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 * lam c ^ 2)]
  -- q4
  have hq4 : lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) * (c⁻¹ * (1 + Real.log c) ^ 2) ≤ lam c ^ 2 * rh * Cm := by
    have h1 := hmis c hcm
    have h2 : lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) * (c⁻¹ * (1 + Real.log c) ^ 2) ≤ lam c * 1 * (Cm * lam c) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hnm1 hl0.le) h1 (by positivity) (by positivity)
    have : lam c * 1 * (Cm * lam c) = lam c ^ 2 * Cm := by ring
    rw [this] at h2
    refine h2.trans ?_
    nlinarith only [mul_nonneg hl2 hCm.le, hrh1, mul_nonneg (mul_nonneg hl2 hCm.le) (sub_nonneg.2 hrh1)]
  -- assemble
  have hcoef : 0 ≤ C0 := hC0
  have hfin := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hq1 hq2) hq3) hq4) hC0
  refine hmain.trans ?_
  have e : C0 * (lam c ^ 2 * (rh / m0) + Bq * c ^ (-(5 / 3) : ℝ) * (r / m0) +
      lam c ^ 2 * rh * (4 * (Cσ / m0 + 1 / kappaComb)) + lam c ^ 2 * rh * Cm) =
      C0 * (1 / m0 + 4 * (Cσ / m0 + 1 / kappaComb) + Cm) * lam c ^ 2 * rh + C0 * (Bq / m0) * c ^ (-(5 / 3) : ℝ) * r := by
    ring
  rw [e] at hfin
  linarith only [hfin]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_diff_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_diff_sigma

/-- Left of the tip: `ξ_* - x ≤ 4 λ (σ̂(ξ_*) - σ̂(x))`. -/
theorem xiStar_sub_x_le (P : CutoffParams) : ∃ ρ c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ x : ℝ, xiStar - ρ ≤ x → x ≤ xiStar → xiStar - x ≤ 4 * lam c * (sigmaHat P c xiStar - sigmaHat P c x) := by
  obtain ⟨ρ, c1m, hρ, hρξ, hc1m, hmono⟩ := sigmaHat_le_iff P
  obtain ⟨ρ2, c12, hρ2, hρ2ξ, hc12, hge⟩ := tauHat_sub_ge P
  refine ⟨min ρ ρ2, max c1m c12, lt_min hρ hρ2, lt_of_le_of_lt (min_le_left _ _) hρξ, le_trans hc1m (le_max_left _ _),
    fun c hc x hx1 hx2 => ?_⟩
  have hc0 : 0 < c := by linarith [le_max_right c1m c12, hc12]
  have hl0 := lam_pos7 hc0
  have hm1 : min ρ ρ2 ≤ ρ := min_le_left _ _
  have hm2 : min ρ ρ2 ≤ ρ2 := min_le_right _ _
  have hxw : x ∈ Set.Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith, by linarith⟩
  have hxw2 : x ∈ Set.Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith, by linarith⟩
  have hsw : xiStar ∈ Set.Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith, by linarith⟩
  have hsw2 : xiStar ∈ Set.Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith, by linarith⟩
  have hm := (hmono c ((le_max_left _ _).trans hc) _ hxw xiStar hsw).1 hx2
  have h4 := hge c ((le_max_right _ _).trans hc) xiStar hsw2 x hxw2
  have ht : tauHat P c x ≤ tauHat P c xiStar := by
    unfold sigmaHat at hm
    exact (div_le_div_iff_of_pos_right hl0).1 hm
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h4
  unfold sigmaHat
  have : 4 * lam c * (tauHat P c xiStar / lam c - tauHat P c x / lam c) = 4 * (tauHat P c xiStar - tauHat P c x) := by
    field_simp
  rw [this]
  linarith

/-- **The lobe `x ≤ ξ_*`**: `|Ξ(x) - Ξ(ξ_*)| ≤ A λ² (1 + |σ̂(x)|)`. -/
theorem xiDet_diff_lobe (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) {Ce : ℝ} :
    ∃ ρ A c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 ≤ A ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → HeightHyps P Ce c →
      ∀ x : ℝ, xiStar - ρ ≤ x → x ≤ xiStar →
        |∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDet P c k x -
            ∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDet P c k xiStar| ≤
          A * lam c ^ 2 * (1 + |sigmaHat P.toCutoffParams c x|) := by
  have hκ := kappaComb_pos
  obtain ⟨ρl, Cl, c1l, hρl, hρlξ, hCl, hc1l, hleft⟩ := xiDet_far_tail_left P hν (Ce := Ce)
  obtain ⟨ρx, c1x, hρx, hρxξ, hc1x, hxs⟩ := xiStar_sub_x_le P.toCutoffParams
  obtain ⟨c1a, hc1a, ha⟩ := airyArg_xiStar_le P.toCutoffParams
  refine ⟨min ρl ρx, 4 * Cl * (1 / kappaComb + 1), max (max c1l c1x) c1a, lt_min hρl hρx,
    lt_of_le_of_lt (min_le_left _ _) hρlξ, by positivity, le_trans hc1l ((le_max_left _ _).trans (le_max_left _ _)),
    fun c hc hH x hx1 hx2 => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcl, hcx⟩, hca⟩ := hc
  have hc0 : 0 < c := by linarith [le_trans hc1l hcl]
  have hl0 := lam_pos7 hc0
  have hm1 : min ρl ρx ≤ ρl := min_le_left _ _
  have hm2 : min ρl ρx ≤ ρx := min_le_right _ _
  have h1 := hleft c hcl hH.1 hH.2.1 hH.2.2 x (by linarith) hx2
  have h2 := hxs c hcx x (by linarith) hx2
  have h3 : -(1 / kappaComb) ≤ sigmaHat P.toCutoffParams c xiStar := by
    have h2 : -(1 : ℝ) ≤ kappaComb * sigmaHat P.toCutoffParams c xiStar := (abs_le.1 (ha c hca)).1
    have h3 : -(1 / kappaComb) = (-1) / kappaComb := by ring
    rw [h3, div_le_iff₀ hκ]; linarith
  have h4 : sigmaHat P.toCutoffParams c xiStar ≤ 1 / kappaComb := by
    have h2 : kappaComb * sigmaHat P.toCutoffParams c xiStar ≤ 1 := (abs_le.1 (ha c hca)).2
    rw [le_div_iff₀ hκ]; linarith
  have habs := le_abs_self (-(sigmaHat P.toCutoffParams c x))
  have habs0 := abs_nonneg (sigmaHat P.toCutoffParams c x)
  rw [abs_neg] at habs
  have h5 : sigmaHat P.toCutoffParams c xiStar - sigmaHat P.toCutoffParams c x ≤
      (1 / kappaComb + 1) * (1 + |sigmaHat P.toCutoffParams c x|) := by
    have : 0 < 1 / kappaComb := by positivity
    nlinarith only [h4, habs, habs0, this]
  have hx0 : 0 ≤ xiStar - x := by linarith
  have h6 : (xiStar - x) * lam c ≤ 4 * lam c ^ 2 * ((1 / kappaComb + 1) * (1 + |sigmaHat P.toCutoffParams c x|)) := by
    have e1 := mul_le_mul_of_nonneg_right h2 hl0.le
    have e2 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 4 * lam c ^ 2)
    have e3 : 4 * lam c * (sigmaHat P.toCutoffParams c xiStar - sigmaHat P.toCutoffParams c x) * lam c =
        4 * lam c ^ 2 * (sigmaHat P.toCutoffParams c xiStar - sigmaHat P.toCutoffParams c x) := by ring
    linarith only [e1, e2, e3]
  have hsum : |∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDet P c k x -
        ∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDet P c k xiStar| ≤
      ∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), |XiDet P c k x - XiDet P c k xiStar| := by
    rw [← sum_sub_distrib]; exact abs_sum_le_sum_abs _ _
  refine hsum.trans (h1.trans ?_)
  calc Cl * ((xiStar - x) * lam c) ≤ Cl * (4 * lam c ^ 2 * ((1 / kappaComb + 1) * (1 + |sigmaHat P.toCutoffParams c x|))) :=
        mul_le_mul_of_nonneg_left h6 hCl.le
    _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_diff_lobe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_diff_lobe


/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The relation `1 + |σ̂(x)| ≥ m₀ n^{2/3}` on the `x`-cell of site `n`. -/
theorem onePlusSigma_geOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ m0 : ℝ, 0 < m0 ∧ m0 ≤ 1 / 2 ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ (n : ℕ) (x : ℝ), 2 ≤ n → n ≤ Nsplit P c →
      (2 < n → chiTildeOf D P c ((n : ℝ) - 1 / 2) ≤ x) → x ≤ chiTildeOf D P c ((n : ℝ) + 1 / 2) →
      m0 * (n : ℝ) ^ (2 / 3 : ℝ) ≤ 1 + |sigmaHatOf D P c x| := by
  have hκ := kappaComb_pos
  obtain ⟨c1u, hc1u, hU⟩ := uSiteOf_eq_chart D P hν
  obtain ⟨ρ, c1m, hρ, hρξ, hc1m, hmono⟩ := sigmaHat_le_iffOf D P
  obtain ⟨Lg, c1l, hLg, hc1l, hgap⟩ := chiTilde_gapOf D P hν
  obtain ⟨Bt, Kw, hBt, hKw, c1T, hc1T, htd⟩ := tilde_derivsOf D P hν
  refine ⟨min (1 / 2) (5 / (4 * kappaComb)), lt_min (by norm_num) (by positivity), min_le_left _ _,
    max (max c1u c1m) (max c1l c1T), le_trans hc1u ((le_max_left _ _).trans (le_max_left _ _)), fun c hc n x hn hnN hxL' hxR => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcu, hcm⟩, hcl, hcT⟩ := hc
  have hc1 : 1 ≤ c := le_trans hc1u hcu
  have hc0 : 0 < c := by linarith
  have hl0 := lam_pos7 hc0
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnr : (n : ℝ) ≤ Nsplit P c := by exact_mod_cast hnN
  have hn0 : (0 : ℝ) < n := by linarith
  have hm0 : min (1 / 2) (5 / (4 * kappaComb)) ≤ 1 / 2 := min_le_left _ _
  have hm1 : 0 < min (1 / 2) (5 / (4 * kappaComb)) := lt_min (by norm_num) (by positivity)
  by_cases h2 : n = 2
  · subst h2
    have hp : ((2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
      have : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      simpa using this
    have := abs_nonneg (sigmaHatOf D P c x)
    have hp0 : 0 ≤ ((2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by positivity) _
    nlinarith only [hp, hm0, hm1, hp0, this]
  · have hn3 : 3 ≤ n := by omega
    have hxL := hxL' (by omega)
    obtain ⟨t1, t2, t3, hCh, hbd, hk'⟩ := htd c hcT
    have hN1' : (1 : ℝ) ≤ Nsplit P c := by linarith
    have hKc : 0 < Kw / c := by positivity
    have hn1 : (2 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      linarith
    obtain ⟨hA1, hA2, -, -⟩ := hk' ((n : ℝ) - 1) (by linarith) (by linarith)
    obtain ⟨hB1, hB2, -, -⟩ := hk' ((n : ℝ) - 1 / 2) (by linarith) (by linarith)
    obtain ⟨-, hC2', -, -⟩ := hk' ((n : ℝ) + 1 / 2) (by linarith) (by linarith)
    have hg := hgap c hcl ((n : ℝ) - 1) ((n : ℝ) - 1 / 2) (by linarith) (by linarith) (by linarith)
    have hpos : 0 < Lg * ((n : ℝ) - 1 / 2) ^ (1 / 3 : ℝ) := mul_pos hLg (Real.rpow_pos_of_pos (by linarith) _)
    have hle : chiTildeOf D P c ((n : ℝ) - 1) ≤ chiTildeOf D P c ((n : ℝ) - 1 / 2) := by
      by_contra hneg
      push Not at hneg
      nlinarith only [hg, hneg, hpos, mul_pos hl0 (by norm_num : (0 : ℝ) < 1 / 2), mul_nonneg hl0.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hxs : chiTildeOf D P c ((n : ℝ) - 1) ≤ x := hle.trans hxL
    have hxw : x ∈ Set.Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith [hρ], by linarith [hxR]⟩
    have hyw : chiTildeOf D P c ((n : ℝ) - 1) ∈ Set.Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith [hρ], by linarith⟩
    have hmo := (hmono c hcm _ hyw x hxw).1 hxs
    have hch := hU c hcu (n - 1) (by omega) (by omega)
    have hcast : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hab := airyZero_abs_bounds (n := n - 1) (by omega)
    have hu : UpperE8.uSiteOf D P c (n - 1) = airyZero (n - 1) := by
      unfold UpperE8.uSiteOf; simp only [show n - 1 ≤ Nsplit P c by omega, ↓reduceIte]
    rw [hu, hcast] at hch
    rw [hcast] at hab
    have hk1 : 2.5 * ((n : ℝ) - 1) ^ (2 / 3 : ℝ) ≤ kappaComb * sigmaHatOf D P c x := by
      have := mul_le_mul_of_nonneg_left hmo hκ.le
      have hh : -(airyZero (n - 1)) = kappaComb * sigmaHatOf D P c (chiTildeOf D P c ((n : ℝ) - 1)) := by linarith
      linarith [hab.1, hh]
    have hp : (n : ℝ) ^ (2 / 3 : ℝ) / 2 ≤ ((n : ℝ) - 1) ^ (2 / 3 : ℝ) := by
      have h1 : ((n : ℝ) / 2) ^ (2 / 3 : ℝ) ≤ ((n : ℝ) - 1) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have h2 : (n : ℝ) ^ (2 / 3 : ℝ) / 2 ≤ ((n : ℝ) / 2) ^ (2 / 3 : ℝ) := by
        rw [Real.div_rpow hn0.le (by norm_num)]
        have : (2 : ℝ) ≤ 2 ^ (2 / 3 : ℝ) → False := fun h => by
          have : (2 : ℝ) ^ (2 / 3 : ℝ) < 2 ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
          simp at this; linarith
        have h3 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
          have : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          simpa using this
        have hn23 : 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hn0.le _
        have h4 : 1 / 2 ≤ 1 / (2 : ℝ) ^ (2 / 3 : ℝ) := by
          apply one_div_le_one_div_of_le (by positivity) h3
        calc (n : ℝ) ^ (2 / 3 : ℝ) / 2 = (n : ℝ) ^ (2 / 3 : ℝ) * (1 / 2) := by ring
          _ ≤ (n : ℝ) ^ (2 / 3 : ℝ) * (1 / (2 : ℝ) ^ (2 / 3 : ℝ)) := mul_le_mul_of_nonneg_left h4 hn23
          _ = _ := by ring
      exact h2.trans h1
    have hn23 : 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hn0.le _
    have hs0 : sigmaHatOf D P c x ≤ |sigmaHatOf D P c x| := le_abs_self _
    have hmin : min (1 / 2) (5 / (4 * kappaComb)) ≤ 5 / (4 * kappaComb) := min_le_right _ _
    have hkk : 5 / 4 * (n : ℝ) ^ (2 / 3 : ℝ) ≤ kappaComb * sigmaHatOf D P c x := by linarith
    have hsig : 5 / (4 * kappaComb) * (n : ℝ) ^ (2 / 3 : ℝ) ≤ sigmaHatOf D P c x := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith only [hkk]
    have := mul_le_mul_of_nonneg_right hmin hn23
    linarith only [this, hsig, hs0]


/-- `x - ξ_* ≤ 4 λ (σ̂(x) - σ̂(ξ_*))` for `ξ_* ≤ x`. -/
theorem x_sub_xiStar_leOf (D : OuterTipDatum) (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar ≤ x → x ≤ xiStar + 1 →
    x - xiStar ≤ 4 * lam c * (sigmaHatOf D P c x - sigmaHatOf D P c xiStar) := by
  obtain ⟨ρ, c1m, hρ, hρξ, hc1m, hmono⟩ := sigmaHat_le_iffOf D P
  obtain ⟨ρ2, c12, hρ2, hρ2ξ, hc12, hge⟩ := tauHat_sub_geOf D P
  refine ⟨max c1m c12, le_trans hc1m (le_max_left _ _), fun c hc x hx1 hx2 => ?_⟩
  have hc0 : 0 < c := by linarith [le_max_right c1m c12, hc12]
  have hl0 := lam_pos7 hc0
  have hxw : x ∈ Set.Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith, by linarith⟩
  have hxw2 : x ∈ Set.Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith, by linarith⟩
  have hsw : xiStar ∈ Set.Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith, by linarith⟩
  have hsw2 : xiStar ∈ Set.Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith, by linarith⟩
  have hm := (hmono c ((le_max_left _ _).trans hc) _ hsw x hxw).1 hx1
  have h4 := hge c ((le_max_right _ _).trans hc) x hxw2 xiStar hsw2
  have ht : tauHatOf D P c xiStar ≤ tauHatOf D P c x := by
    unfold sigmaHatOf at hm
    exact (div_le_div_iff_of_pos_right hl0).1 hm
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h4
  unfold sigmaHatOf
  have : 4 * lam c * (tauHatOf D P c x / lam c - tauHatOf D P c xiStar / lam c) = 4 * (tauHatOf D P c x - tauHatOf D P c xiStar) := by
    field_simp
  rw [this]
  linarith


/-- `σ̂ ≤ C n^{2/3}` on `[ξ_*, χ̃_{n+1/2}]` (cell 1 merged into the cell of site 2). -/
theorem sigmaHat_le_cell'Of (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ (n : ℕ) (x : ℝ), 2 ≤ n → n ≤ Nsplit P c → xiStar ≤ x → x ≤ chiTildeOf D P c ((n : ℝ) + 1 / 2) →
      sigmaHatOf D P c x ≤ C * (n : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨Cs, c1s, hCs, hc1s, hcell⟩ := sigmaHat_cell_leOf D P hν
  obtain ⟨ρ, c1m, hρ, hρξ, hc1m, hmono⟩ := sigmaHat_le_iffOf D P
  obtain ⟨Lg, c1l, hLg, hc1l, hgap⟩ := chiTilde_gapOf D P hν
  obtain ⟨Bt, Kw, hBt, hKw, c1T, hc1T, htd⟩ := tilde_derivsOf D P hν
  refine ⟨Cs, max (max c1s c1m) (max c1l c1T), hCs, le_trans hc1s ((le_max_left _ _).trans (le_max_left _ _)),
    fun c hc n x hn hnN hx0 hxR => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcs, hcm⟩, hcl, hcT⟩ := hc
  have hc0 : 0 < c := by linarith [le_trans hc1s hcs, hc1s]
  have hl0 := lam_pos7 hc0
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnr : (n : ℝ) ≤ Nsplit P c := by exact_mod_cast hnN
  obtain ⟨t1, t2, t3, hCh, hbd, hk'⟩ := htd c hcT
  have hN1' : (1 : ℝ) ≤ Nsplit P c := by linarith
  have hKc : 0 < Kw / c := by positivity
  obtain ⟨-, hR2, -, -⟩ := hk' ((n : ℝ) + 1 / 2) (by linarith) (by linarith)
  have hg := hgap c hcl ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) (by linarith) (by linarith) (by linarith)
  have hpos : 0 < Lg * ((n : ℝ) + 1 / 2) ^ (1 / 3 : ℝ) := mul_pos hLg (Real.rpow_pos_of_pos (by linarith) _)
  have hle : chiTildeOf D P c ((n : ℝ) - 1 / 2) ≤ chiTildeOf D P c ((n : ℝ) + 1 / 2) := by
    by_contra hneg
    push Not at hneg
    nlinarith only [hg, hneg, hpos, mul_pos hl0 (by norm_num : (0 : ℝ) < 1 / 2)]
  have hup := hcell c hcs n hn (by linarith) (chiTildeOf D P c ((n : ℝ) + 1 / 2)) hle le_rfl
  obtain ⟨-, hR2', -, -⟩ := hk' ((n : ℝ) + 1 / 2) (by linarith) (by linarith)
  obtain ⟨hL2, -, -, -⟩ := hk' ((n : ℝ) + 1 / 2) (by linarith) (by linarith)
  have hxw : x ∈ Set.Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith, by linarith⟩
  have hyw : chiTildeOf D P c ((n : ℝ) + 1 / 2) ∈ Set.Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith, by linarith⟩
  exact ((hmono c hcm x hxw _ hyw).1 hxR).trans hup



/-- Left of the tip: `ξ_* - x ≤ 4 λ (σ̂(ξ_*) - σ̂(x))`. -/
theorem xiStar_sub_x_leOf (D : OuterTipDatum) (P : CutoffParams) : ∃ ρ c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ x : ℝ, xiStar - ρ ≤ x → x ≤ xiStar → xiStar - x ≤ 4 * lam c * (sigmaHatOf D P c xiStar - sigmaHatOf D P c x) := by
  obtain ⟨ρ, c1m, hρ, hρξ, hc1m, hmono⟩ := sigmaHat_le_iffOf D P
  obtain ⟨ρ2, c12, hρ2, hρ2ξ, hc12, hge⟩ := tauHat_sub_geOf D P
  refine ⟨min ρ ρ2, max c1m c12, lt_min hρ hρ2, lt_of_le_of_lt (min_le_left _ _) hρξ, le_trans hc1m (le_max_left _ _),
    fun c hc x hx1 hx2 => ?_⟩
  have hc0 : 0 < c := by linarith [le_max_right c1m c12, hc12]
  have hl0 := lam_pos7 hc0
  have hm1 : min ρ ρ2 ≤ ρ := min_le_left _ _
  have hm2 : min ρ ρ2 ≤ ρ2 := min_le_right _ _
  have hxw : x ∈ Set.Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith, by linarith⟩
  have hxw2 : x ∈ Set.Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith, by linarith⟩
  have hsw : xiStar ∈ Set.Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith, by linarith⟩
  have hsw2 : xiStar ∈ Set.Icc (xiStar - ρ2) (xiStar + 2) := ⟨by linarith, by linarith⟩
  have hm := (hmono c ((le_max_left _ _).trans hc) _ hxw xiStar hsw).1 hx2
  have h4 := hge c ((le_max_right _ _).trans hc) xiStar hsw2 x hxw2
  have ht : tauHatOf D P c x ≤ tauHatOf D P c xiStar := by
    unfold sigmaHatOf at hm
    exact (div_le_div_iff_of_pos_right hl0).1 hm
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h4
  unfold sigmaHatOf
  have : 4 * lam c * (tauHatOf D P c xiStar / lam c - tauHatOf D P c x / lam c) = 4 * (tauHatOf D P c xiStar - tauHatOf D P c x) := by
    field_simp
  rw [this]
  linarith


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.onePlusSigma_geOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms onePlusSigma_geOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.x_sub_xiStar_leOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms x_sub_xiStar_leOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.sigmaHat_le_cell'Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaHat_le_cell'Of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiStar_sub_x_leOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiStar_sub_x_leOf

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem xiDet_diff_sigmaOf (D : UpperDatum) : ∃ νs : ℝ, 0 < νs ∧ νs ≤ kTip / 10 ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs →
    Km P.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI → ∀ Ce : ℝ, ∃ A B c1 : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 1 ≤ c1 ∧
      ∀ c : ℝ, c1 ≤ c → HeightHypsOf D P Ce c →
      ∀ (n : ℕ) (x : ℝ), 2 ≤ n → n ≤ Nsplit P.toCutoffParams c →
        xiStar ≤ x → (2 < n → chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) - 1 / 2) ≤ x) →
        x ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n : ℝ) + 1 / 2) →
        |∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDetOf D P c k x -
            ∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDetOf D P c k xiStar| ≤
          |XiDetOf D P c n x| + A * lam c ^ 2 * (1 + |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x|) ^ (1 / 2 : ℝ) +
            B * c ^ (-(5 / 3) : ℝ) * (1 + |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x|) := by
  obtain ⟨νs, hνs, hνs10, Km, hdiff⟩ := xiDet_diff_cellOf D
  refine ⟨νs, hνs, hνs10, Km, fun P hP hK hCI Ce => ?_⟩
  have hk := kTip_pos
  have hκ := kappaComb_pos
  have hν : P.ν0 ≤ kTip / 10 := hP.trans hνs10
  obtain ⟨C0, c1d, hC0, hc1d, hd⟩ := hdiff P hP hK hCI Ce
  obtain ⟨Cm, c1m, hCm, hc1m, hmis⟩ := mis_le_lam
  obtain ⟨m0, hm0, hm0h, c1o, hc1o, hone⟩ := onePlusSigma_geOf D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨c1x, hc1x, hxs⟩ := x_sub_xiStar_leOf D.toOuterTipDatum P.toCutoffParams
  obtain ⟨Cσ, c1σ, hCσ, hc1σ, hσ⟩ := sigmaHat_le_cell'Of D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨Bq, hBq, hlam3⟩ := lam3_n13_le
  obtain ⟨c1a, hc1a, ha⟩ := airyArg_xiStar_leOf D.toOuterTipDatum P.toCutoffParams
  obtain ⟨Bt, Kw, hBt, hKw, c1T0, hc1T0, htd⟩ := tilde_derivsOf D.toOuterTipDatum P.toCutoffParams hν
  refine ⟨C0 * (1 / m0 + 4 * (Cσ / m0 + 1 / kappaComb) + Cm), C0 * (Bq / m0), max (max (max c1d c1m) (max c1o c1x)) (max (max c1σ c1a) c1T0),
    by positivity, by positivity, le_trans hc1d (le_trans (le_max_left _ _) ((le_max_left _ _).trans (le_max_left _ _))),
    fun c hc hH n x hn hnN hx0 hxL hxR => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcd, hcm⟩, hco, hcx⟩, ⟨hcσ, hca⟩, hcT⟩ := hc
  have hc1 : 1 ≤ c := le_trans hc1d hcd
  have hc0 : 0 < c := by linarith
  have hl0 := lam_pos7 hc0
  set N := Nsplit P.toCutoffParams c with hN
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnr : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hn0 : (0 : ℝ) < n := by linarith
  have hNle : (N : ℝ) ≤ P.ν0 * c := Nat.floor_le (by have := P.ν0_pos; positivity)
  have hnK : (n : ℝ) ≤ kTip * c := by nlinarith only [hNle, hnr, hν, hc0, P.ν0_pos]
  have hmain := hd c hcd hH n x hn hnN hx0 hxL hxR
  have hom := hone c hco n x hn hnN hxL hxR
  have hsig := hσ c hcσ n x hn hnN hx0 hxR
  -- the cell lies in [ξ*, ξ*+1]
  have hxw : xiStar ≤ x ∧ x ≤ xiStar + 1 := by
    obtain ⟨t1, t2, t3, hCh, hbd, hk'⟩ := htd c hcT
    have hKc : 0 < Kw / c := by positivity
    have hN1' : (1 : ℝ) ≤ N := by linarith
    obtain ⟨-, hR2, -, -⟩ := hk' ((n : ℝ) + 1 / 2) (by linarith) (by linarith)
    exact ⟨hx0, by linarith⟩
  set r : ℝ := 1 + |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x| with hr
  have hr1 : 1 ≤ r := by have := abs_nonneg (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x); linarith
  set rh : ℝ := r ^ (1 / 2 : ℝ) with hrh
  have hrh1 : 1 ≤ rh := Real.one_le_rpow hr1 (by norm_num)
  have hrh2 : rh ^ 2 = r := by
    rw [hrh, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hn13 : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hn0.le _
  have hn13sq : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hn23 : 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hn0.le _
  have hn23r : (n : ℝ) ^ (2 / 3 : ℝ) ≤ r / m0 := by rw [le_div_iff₀ hm0]; linarith [hom]
  have hn13r : (n : ℝ) ^ (1 / 3 : ℝ) ≤ rh / m0 := by
    have h1 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 ≤ (rh / m0) ^ 2 := by
      rw [hn13sq, div_pow, hrh2]
      calc (n : ℝ) ^ (2 / 3 : ℝ) ≤ r / m0 := hn23r
        _ ≤ r / m0 ^ 2 := by
          apply div_le_div_of_nonneg_left (by linarith) (by positivity)
          nlinarith only [hm0, hm0h]
    exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) h1
  have hnm : (n : ℝ) ^ (-(1 / 3) : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hn0]; norm_num
  have hnm0 : 0 ≤ (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg hn0.le _
  have hnm1 : (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hl2 : 0 ≤ lam c ^ 2 := by positivity
  -- q1
  have hq1 : lam c ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) ≤ lam c ^ 2 * (rh / m0) := mul_le_mul_of_nonneg_left hn13r hl2
  -- q2
  have hq2 : lam c ^ 3 * (n : ℝ) ≤ Bq * c ^ (-(5 / 3) : ℝ) * (r / m0) := by
    have h1 := hlam3 c hc1 (n : ℝ) hn0.le hnK
    have e : lam c ^ 3 * (n : ℝ) = (lam c ^ 3 * (n : ℝ) ^ (1 / 3 : ℝ)) * (n : ℝ) ^ (2 / 3 : ℝ) := by
      have : (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hn0]; norm_num
      conv_lhs => rw [this]
      ring
    rw [e]
    exact mul_le_mul h1 hn23r hn23 (by positivity)
  -- q3
  have hξ : -(1 / kappaComb) ≤ sigmaHatOf D.toOuterTipDatum P.toCutoffParams c xiStar := by
    have h2 : -(1 : ℝ) ≤ kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c xiStar := (abs_le.1 (ha c hca)).1
    have h3 : -(1 / kappaComb) = (-1) / kappaComb := by ring
    rw [h3, div_le_iff₀ hκ]; linarith
  have hx4 := hxs c hcx x hxw.1 hxw.2
  have hx5 : x - xiStar ≤ 4 * lam c * (Cσ * (n : ℝ) ^ (2 / 3 : ℝ) + 1 / kappaComb) := by
    refine hx4.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith
  have hq3 : lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) * (x - xiStar) ≤ lam c ^ 2 * rh * (4 * (Cσ / m0 + 1 / kappaComb)) := by
    have h1 : lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) * (x - xiStar) ≤
        lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) * (4 * lam c * (Cσ * (n : ℝ) ^ (2 / 3 : ℝ) + 1 / kappaComb)) :=
      mul_le_mul_of_nonneg_left hx5 (by positivity)
    have h2 : lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) * (4 * lam c * (Cσ * (n : ℝ) ^ (2 / 3 : ℝ) + 1 / kappaComb)) =
        4 * lam c ^ 2 * (Cσ * (n : ℝ) ^ (1 / 3 : ℝ) + (n : ℝ) ^ (-(1 / 3) : ℝ) * (1 / kappaComb)) := by
      rw [← hnm]; ring
    rw [h2] at h1
    refine h1.trans ?_
    have h3 : Cσ * (n : ℝ) ^ (1 / 3 : ℝ) + (n : ℝ) ^ (-(1 / 3) : ℝ) * (1 / kappaComb) ≤
        rh * (Cσ / m0 + 1 / kappaComb) := by
      have a1 : Cσ * (n : ℝ) ^ (1 / 3 : ℝ) ≤ Cσ * (rh / m0) := mul_le_mul_of_nonneg_left hn13r hCσ
      have a2 : (n : ℝ) ^ (-(1 / 3) : ℝ) * (1 / kappaComb) ≤ rh * (1 / kappaComb) :=
        mul_le_mul_of_nonneg_right (hnm1.trans hrh1) (by positivity)
      have : Cσ * (rh / m0) = rh * (Cσ / m0) := by ring
      nlinarith only [a1, a2, this]
    nlinarith only [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 * lam c ^ 2)]
  -- q4
  have hq4 : lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) * (c⁻¹ * (1 + Real.log c) ^ 2) ≤ lam c ^ 2 * rh * Cm := by
    have h1 := hmis c hcm
    have h2 : lam c * (n : ℝ) ^ (-(1 / 3) : ℝ) * (c⁻¹ * (1 + Real.log c) ^ 2) ≤ lam c * 1 * (Cm * lam c) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hnm1 hl0.le) h1 (by positivity) (by positivity)
    have : lam c * 1 * (Cm * lam c) = lam c ^ 2 * Cm := by ring
    rw [this] at h2
    refine h2.trans ?_
    nlinarith only [mul_nonneg hl2 hCm.le, hrh1, mul_nonneg (mul_nonneg hl2 hCm.le) (sub_nonneg.2 hrh1)]
  -- assemble
  have hcoef : 0 ≤ C0 := hC0
  have hfin := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hq1 hq2) hq3) hq4) hC0
  refine hmain.trans ?_
  have e : C0 * (lam c ^ 2 * (rh / m0) + Bq * c ^ (-(5 / 3) : ℝ) * (r / m0) +
      lam c ^ 2 * rh * (4 * (Cσ / m0 + 1 / kappaComb)) + lam c ^ 2 * rh * Cm) =
      C0 * (1 / m0 + 4 * (Cσ / m0 + 1 / kappaComb) + Cm) * lam c ^ 2 * rh + C0 * (Bq / m0) * c ^ (-(5 / 3) : ℝ) * r := by
    ring
  rw [e] at hfin
  linarith only [hfin]


/-- **The lobe `x ≤ ξ_*`**: `|Ξ(x) - Ξ(ξ_*)| ≤ A λ² (1 + |σ̂(x)|)`. -/
theorem xiDet_diff_lobeOf (D : UpperDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) {Ce : ℝ} :
    ∃ ρ A c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 ≤ A ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → HeightHypsOf D P Ce c →
      ∀ x : ℝ, xiStar - ρ ≤ x → x ≤ xiStar →
        |∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDetOf D P c k x -
            ∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDetOf D P c k xiStar| ≤
          A * lam c ^ 2 * (1 + |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x|) := by
  have hκ := kappaComb_pos
  obtain ⟨ρl, Cl, c1l, hρl, hρlξ, hCl, hc1l, hleft⟩ := xiDet_far_tail_leftOf D P hν (Ce := Ce)
  obtain ⟨ρx, c1x, hρx, hρxξ, hc1x, hxs⟩ := xiStar_sub_x_leOf D.toOuterTipDatum P.toCutoffParams
  obtain ⟨c1a, hc1a, ha⟩ := airyArg_xiStar_leOf D.toOuterTipDatum P.toCutoffParams
  refine ⟨min ρl ρx, 4 * Cl * (1 / kappaComb + 1), max (max c1l c1x) c1a, lt_min hρl hρx,
    lt_of_le_of_lt (min_le_left _ _) hρlξ, by positivity, le_trans hc1l ((le_max_left _ _).trans (le_max_left _ _)),
    fun c hc hH x hx1 hx2 => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcl, hcx⟩, hca⟩ := hc
  have hc0 : 0 < c := by linarith [le_trans hc1l hcl]
  have hl0 := lam_pos7 hc0
  have hm1 : min ρl ρx ≤ ρl := min_le_left _ _
  have hm2 : min ρl ρx ≤ ρx := min_le_right _ _
  have h1 := hleft c hcl hH.1 hH.2.1 hH.2.2 x (by linarith) hx2
  have h2 := hxs c hcx x (by linarith) hx2
  have h3 : -(1 / kappaComb) ≤ sigmaHatOf D.toOuterTipDatum P.toCutoffParams c xiStar := by
    have h2 : -(1 : ℝ) ≤ kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c xiStar := (abs_le.1 (ha c hca)).1
    have h3 : -(1 / kappaComb) = (-1) / kappaComb := by ring
    rw [h3, div_le_iff₀ hκ]; linarith
  have h4 : sigmaHatOf D.toOuterTipDatum P.toCutoffParams c xiStar ≤ 1 / kappaComb := by
    have h2 : kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c xiStar ≤ 1 := (abs_le.1 (ha c hca)).2
    rw [le_div_iff₀ hκ]; linarith
  have habs := le_abs_self (-(sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x))
  have habs0 := abs_nonneg (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)
  rw [abs_neg] at habs
  have h5 : sigmaHatOf D.toOuterTipDatum P.toCutoffParams c xiStar - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x ≤
      (1 / kappaComb + 1) * (1 + |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x|) := by
    have : 0 < 1 / kappaComb := by positivity
    nlinarith only [h4, habs, habs0, this]
  have hx0 : 0 ≤ xiStar - x := by linarith
  have h6 : (xiStar - x) * lam c ≤ 4 * lam c ^ 2 * ((1 / kappaComb + 1) * (1 + |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x|)) := by
    have e1 := mul_le_mul_of_nonneg_right h2 hl0.le
    have e2 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 4 * lam c ^ 2)
    have e3 : 4 * lam c * (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c xiStar - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) * lam c =
        4 * lam c ^ 2 * (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c xiStar - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) := by ring
    linarith only [e1, e2, e3]
  have hsum : |∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDetOf D P c k x -
        ∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), XiDetOf D P c k xiStar| ≤
      ∑ k ∈ Icc 2 (2 * Nsplit P.toCutoffParams c), |XiDetOf D P c k x - XiDetOf D P c k xiStar| := by
    rw [← sum_sub_distrib]; exact abs_sum_le_sum_abs _ _
  refine hsum.trans (h1.trans ?_)
  calc Cl * ((xiStar - x) * lam c) ≤ Cl * (4 * lam c ^ 2 * ((1 / kappaComb + 1) * (1 + |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x|))) :=
        mul_le_mul_of_nonneg_left h6 hCl.le
    _ = _ := by ring


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_diff_sigmaOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_diff_sigmaOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_diff_lobeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_diff_lobeOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
