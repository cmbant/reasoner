module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Cl2

/-!
# FIVE-U package E8, part 14: clause (ii), the low cells `∑_{n ≤ n_0} Π_n(0) ≤ C' c^{-1/3} δ`

For `2 ≤ n ≤ n_0 ≤ N_split`: `u_n = a_n`, so `Π_n(0) ≤ C_T ε_{n,u}²/(a_1 - a_n)` (`pi0_le`), `ε_{n,u}² ≤ C_s η_n² n^{-2/3}`
(`site_data3`), `η_n² ≤ (cosh(2πη_n) - 1)/(2π²)` with `cosh(2πη_n) - 1 = cosh y - 1 ≤ y²`, `y = 2π C_I c^{-1/6} δ^{1/2}` (design, `n ≤ n_0`),
so `Π_n(0) ≤ C_T C_s (10/9) · 2 C_I² c^{-1/3} δ`.  `C' = n_0 C_T C_s (10/9) 2 C_I²` depends on `P` only.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Window
  FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.Upper.Comb

/-- `cosh y - 1 ≤ y²` for `y² ≤ 1`. -/
lemma cosh_sub_one_le {y : ℝ} (hy : y ^ 2 ≤ 1) : Real.cosh y - 1 ≤ y ^ 2 := by
  have h1 := Real.cosh_le_exp_half_sq y
  have h2 := exp_sub_one_le (x := y ^ 2 / 2) (by positivity) (by linarith)
  linarith

/-- The low-cell height: `η_n² ≤ 2 C_I² c^{-1/3} δ` for `2 ≤ n ≤ n_0`, `c > 1`, `y² ≤ 1`. -/
lemma eta_sq_low (P : UpperParams) {c : ℝ} (hc : 1 < c) {n : ℕ} (hn : n ≤ P.n0)
    (hy : (2 * π * (P.CI * c ^ (-(1 / 6) : ℝ) * (delta P.toCutoffParams c) ^ (1 / 2 : ℝ))) ^ 2 ≤ 1) :
    eta P c n ^ 2 ≤ 2 * P.CI ^ 2 * (c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c) := by
  have hc0 : 0 < c := by linarith
  have hδ0 : 0 < delta P.toCutoffParams c := by
    unfold delta
    have := P.Kδ_pos
    have : 0 < Real.log c := Real.log_pos hc
    have : 0 < c ^ (-1 : ℝ) := Real.rpow_pos_of_pos hc0 _
    positivity
  set y : ℝ := 2 * π * (P.CI * c ^ (-(1 / 6) : ℝ) * (delta P.toCutoffParams c) ^ (1 / 2 : ℝ)) with hydef
  have hCI := P.one_le_CI
  have hy0 : 0 < y := by
    have : 0 < c ^ (-(1 / 6) : ℝ) := Real.rpow_pos_of_pos hc0 _
    have : 0 < (delta P.toCutoffParams c) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hδ0 _
    have := Real.pi_pos
    rw [hydef]; positivity
  have hcosh : coshm1 P c n = Real.cosh y - 1 := by
    simp only [coshm1, hn, ↓reduceIte, hydef]
  have hr : 0 < Real.cosh y - 1 := by
    have := one_add_sq_div_two_le_cosh' hy0.le
    nlinarith only [this, sq_pos_of_pos hy0]
  have hη : eta P c n ^ 2 ≤ (Real.cosh y - 1) / (2 * π ^ 2) := by
    unfold eta
    rw [hcosh]
    exact eta_sq_le hr
  have hr2 : Real.cosh y - 1 ≤ y ^ 2 := cosh_sub_one_le hy
  have hy2 : y ^ 2 = (2 * π) ^ 2 * P.CI ^ 2 * (c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c) := by
    have e1 : (c ^ (-(1 / 6) : ℝ)) ^ 2 = c ^ (-(1 / 3) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    have e2 : ((delta P.toCutoffParams c) ^ (1 / 2 : ℝ)) ^ 2 = delta P.toCutoffParams c := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hδ0.le]
    rw [hydef]; simp only [mul_pow]; rw [e1, e2]; ring
  have hpi := Real.pi_pos
  calc eta P c n ^ 2 ≤ (Real.cosh y - 1) / (2 * π ^ 2) := hη
    _ ≤ y ^ 2 / (2 * π ^ 2) := by gcongr
    _ = 2 * P.CI ^ 2 * (c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c) := by
        rw [hy2]; field_simp

/-- **`E8` (ii), the low cells**. -/
theorem e8cl4 : UniformEstBuf E8Cl4 := by
  obtain ⟨r0, hr0, hS⟩ := site_data3
  refine ⟨r0, hr0, fun rs hrs hrs' => ?_⟩
  obtain ⟨R, hR, hRP⟩ := hS rs hrs hrs'
  refine ⟨R, hR, fun P0 hP0 => ?_⟩
  obtain ⟨Cs, hCs, hP⟩ := hRP P0 hP0
  obtain ⟨C0, hC0, hZ⟩ := deltaWKB_le_exists
  have hCs0 : 0 ≤ Cs := by linarith
  have hν := P0.ν0_pos
  have hkt := kTip_pos
  set Kr : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * (P0.ν0 / kTip) ^ (2 / 3 : ℝ) with hKr
  have hKr0 : 0 ≤ Kr := by positivity
  set C_H : ℝ := (Cs * Kr + C0) + (Cs * Kr + 1) with hCH
  have hCH0 : 0 < C_H := by have := mul_nonneg hCs0 hKr0; positivity
  obtain ⟨CT, hCT, hTT⟩ := airyProdTailExcept_le_unif 1 hCH0
  refine ⟨1, le_rfl, fun P hPP hRok => ?_⟩
  have hCI := P.one_le_CI
  have hKδ := P.Kδ_pos
  set β : ℝ := CT * Cs * (10 / 9) * (2 * P.CI ^ 2) with hβ
  have hβ0 : 0 ≤ β := by positivity
  refine ⟨(P.n0 : ℝ) * β, by positivity, fun D hD => ?_⟩
  obtain ⟨c0', hP1c⟩ := hP P hPP hRok D hD
  subst hPP
  refine ⟨max c0' (max (2 / P.ν0 + (P.n0 + 1) / P.ν0) (max 2 (3 * (2 * π * P.CI) ^ 2 * P.Kδ))), fun c hc d hd => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hcc0, hcν, hc2, hcy⟩ := hc
  have hc1 : 1 < c := by linarith
  have hc0 : 0 < c := by linarith
  have hν0 := P.ν0_pos
  have hcν' : 2 + (P.n0 + 1) ≤ P.ν0 * c := by
    have h1 : (2 + (P.n0 + 1)) / P.ν0 ≤ c := by rwa [← add_div] at hcν
    have := (div_le_iff₀ hν0).mp h1
    linarith only [this]
  obtain ⟨hδ, hε, hε3⟩ := hP1c c hcc0 d hd
  have hlam0 := lam_pos' hc0
  have hsu := sites_unif P hc0 hCs0 hC0.le (fun k hk => hZ k hk) hδ hε
  have hT : ∀ n : ℕ, 2 ≤ n → ∀ T : ℝ, airyProdTailExcept 1 n (uSite P.toCutoffParams c) (epsU P c)
      (airyZero n : ℂ) = (T : ℂ) → T ≤ CT := fun n hn T hT' =>
    hTT (uSite P.toCutoffParams c) (epsU P c) hsu n (by omega) T hT'
  have hfl : (P.ν0 * c) - 1 < (Nsplit P.toCutoffParams c : ℝ) := by
    have h := Nat.lt_floor_add_one (P.ν0 * c)
    have e : (Nsplit P.toCutoffParams c : ℝ) = (⌊P.ν0 * c⌋₊ : ℝ) := rfl
    linarith only [h, e]
  have hn0N : P.n0 ≤ Nsplit P.toCutoffParams c := by
    have : (P.n0 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by linarith only [hfl, hcν']
    exact_mod_cast this
  -- the smallness of `y²`
  have hy : (2 * π * (P.CI * c ^ (-(1 / 6) : ℝ) * (delta P.toCutoffParams c) ^ (1 / 2 : ℝ))) ^ 2 ≤ 1 := by
    have hδ0 : 0 ≤ delta P.toCutoffParams c := by
      unfold delta
      have : 0 < Real.log c := Real.log_pos hc1
      have : 0 < c ^ (-1 : ℝ) := Real.rpow_pos_of_pos hc0 _
      positivity
    have e1 : (c ^ (-(1 / 6) : ℝ)) ^ 2 = c ^ (-(1 / 3) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    have e2 : ((delta P.toCutoffParams c) ^ (1 / 2 : ℝ)) ^ 2 = delta P.toCutoffParams c := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hδ0]
    have hyeq : (2 * π * (P.CI * c ^ (-(1 / 6) : ℝ) * (delta P.toCutoffParams c) ^ (1 / 2 : ℝ))) ^ 2 =
        (2 * π) ^ 2 * P.CI ^ 2 * (c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c) := by
      simp only [mul_pow]; rw [e1, e2]; ring
    rw [hyeq]
    -- c^{-1/3} δ ≤ 3 Kδ / c
    have hlog : Real.log c ≤ c ^ (1 / 3 : ℝ) / (1 / 3) := Real.log_le_rpow_div hc0.le (by norm_num)
    have e3 : c ^ (-(1 / 3) : ℝ) * c ^ (1 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hc0]; norm_num
    have hδ' : c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c ≤ 3 * P.Kδ / c := by
      unfold delta
      rw [Real.rpow_neg_one]
      have h1 : c ^ (-(1 / 3) : ℝ) * (P.Kδ * c⁻¹ * Real.log c) ≤
          c ^ (-(1 / 3) : ℝ) * (P.Kδ * c⁻¹ * (c ^ (1 / 3 : ℝ) / (1 / 3))) := by
        gcongr
      refine h1.trans (le_of_eq ?_)
      field_simp
      nlinarith only [e3]
    have hA : (2 * π) ^ 2 * P.CI ^ 2 * (3 * P.Kδ / c) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hc0]
      nlinarith only [hcy, Real.pi_pos, sq_nonneg P.CI]
    calc (2 * π) ^ 2 * P.CI ^ 2 * (c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c)
        ≤ (2 * π) ^ 2 * P.CI ^ 2 * (3 * P.Kδ / c) := by gcongr
      _ ≤ 1 := hA
  show ∑ n ∈ Finset.Icc 2 P.n0, Pi0 P c n ≤ (P.n0 : ℝ) * β * c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c
  have hterm : ∀ n ∈ Finset.Icc 2 P.n0, Pi0 P c n ≤ β * (c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c) := by
    intro n hn
    obtain ⟨hn2, hnn0⟩ := Finset.mem_Icc.mp hn
    have hnN : n ≤ Nsplit P.toCutoffParams c := hnn0.trans hn0N
    have hu : uSite P.toCutoffParams c n = airyZero n := by simp only [uSite, hnN, ite_true]
    have h1 := pi0_le P c hT hn2
    rw [hu, sub_self] at h1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hg := g_ge hn2
    have hp1 : 1 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    have hg' : 9 / 10 ≤ airyZero 1 - airyZero n := by linarith
    have hε3n := hε3 n hn2 (by omega)
    have hq1 : (n : ℝ) ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
    have hη := eta_sq_low P hc1 hnn0 hy
    have hE0 : 0 ≤ eta P c n ^ 2 := sq_nonneg _
    have hε2 : epsU P c n ^ 2 ≤ Cs * (2 * P.CI ^ 2 * (c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c)) := by
      calc epsU P c n ^ 2 ≤ Cs * eta P c n ^ 2 * (n : ℝ) ^ (-(2 / 3) : ℝ) := hε3n
        _ ≤ Cs * eta P c n ^ 2 * 1 := mul_le_mul_of_nonneg_left hq1 (mul_nonneg hCs0 hE0)
        _ = Cs * eta P c n ^ 2 := mul_one _
        _ ≤ _ := mul_le_mul_of_nonneg_left hη hCs0
    have hgpos : 0 < airyZero 1 - airyZero n := by linarith
    have hE : 0 ≤ epsU P c n ^ 2 := sq_nonneg _
    calc Pi0 P c n ≤ CT * (0 ^ 2 + epsU P c n ^ 2) / (airyZero 1 - airyZero n) := h1
      _ ≤ CT * (0 ^ 2 + epsU P c n ^ 2) / (9 / 10) := by
          gcongr
      _ = CT * epsU P c n ^ 2 * (10 / 9) := by ring
      _ ≤ CT * (Cs * (2 * P.CI ^ 2 * (c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c))) * (10 / 9) := by
          gcongr
      _ = β * (c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c) := by rw [hβ]; ring
  calc ∑ n ∈ Finset.Icc 2 P.n0, Pi0 P c n
      ≤ ∑ n ∈ Finset.Icc 2 P.n0, β * (c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c) := Finset.sum_le_sum hterm
    _ = ((P.n0 - 1 : ℕ) : ℝ) * (β * (c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c)) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; congr 2
    _ ≤ (P.n0 : ℝ) * (β * (c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c)) := by
        have hδ0 : 0 ≤ c ^ (-(1 / 3) : ℝ) * delta P.toCutoffParams c := by
          unfold delta
          have : 0 < Real.log c := Real.log_pos hc1
          have : 0 < c ^ (-1 : ℝ) := Real.rpow_pos_of_pos hc0 _
          have : 0 < c ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hc0 _
          positivity
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (mul_nonneg hβ0 hδ0)
    _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.e8cl4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8cl4

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
