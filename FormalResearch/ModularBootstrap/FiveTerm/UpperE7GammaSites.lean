module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Gamma
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1SSize
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Tilde
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Scale

/-!
# FIVE-U package E7, part 27: the site increments `|χ̃(n ± m) - χ̃(n)| ≤ K m/n` and `γ` on the sites (E7.8b (b))

`chiTilde_deriv_bound`: `a χ̃'(a) ≤ C_d` for `1 ≤ a ≤ 2N_split` (`tilde_derivs`: `χ̃' = S'/τ̂'(χ̃)`, `τ̂' ≥ 1/2`;
`S_sizes`: `a S' ≤ C ε`, `ε = λ a^{2/3} ≤ 2/5`).  `chiTilde_incr`: `|χ̃(n ± m) - χ̃(n)| ≤ 2 C_d m/n` for `2m ≤ n`, `n + m ≤ 2N`.
`gamma_sites`: with `γ(a) = Γ_x(χ̃(a))`: `|γ(n)| ≤ Mλ`, `|γ(n ± m) - γ(n)| ≤ M' λ m/n`.  Class: proved.
-/

@[expose] public section

open Set

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.FiveTerm.UpperE6

theorem chiTilde_deriv_bound (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ Cd c1 : ℝ, 0 ≤ Cd ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P c : ℝ) →
      0 ≤ deriv (chiTilde P c) a ∧ a * deriv (chiTilde P c) a ≤ Cd := by
  obtain ⟨B, Kw, hB, hKw, c1t, hc1t, htd⟩ := tilde_derivs P hν
  obtain ⟨L, Cc, hL, hCc, c1S, hc1S, hS⟩ := S_sizes P hB hKw
  have hν0 := P.ν0_pos
  have hk := kTip_pos
  refine ⟨2 * Cc * (2 / 5), max (max c1t c1S) (2 / P.ν0), by positivity, le_trans hc1t
    ((le_max_left _ _).trans (le_max_left _ _)), fun c hc a ha ha2 => ?_⟩
  have hct : c1t ≤ c := (le_max_left _ _).trans (le_max_left _ _) |>.trans hc
  have hcS : c1S ≤ c := (le_max_right _ _).trans (le_max_left _ _) |>.trans hc
  have hcN : 2 / P.ν0 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith [hc1t]
  obtain ⟨t1, t2, t3, -, hT, hchi⟩ := htd c hct
  obtain ⟨hcl, hcu, -, hd1, -, -⟩ := hchi a ha ha2
  have hNle : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hac : a ≤ kTip / 4 * c := by nlinarith only [ha2, hNle, hν, hc0, hk]
  obtain ⟨hs1, -, hs2, -, -⟩ := hS c hcS t1 t2 t3 hT a ha hac
  have ht1 := (hT _ hcl hcu).1
  have hε := epsA_le hc0 (by linarith : 0 < a) hac
  have hsj : a * sj1 P c t1 a ≤ Cc * (2 / 5) := by
    calc _ ≤ Cc * epsA c a := hs2
      _ ≤ _ := mul_le_mul_of_nonneg_left hε hCc.le
  have hinv : (t1 (chiTilde P c a))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hinv0 : 0 ≤ (t1 (chiTilde P c a))⁻¹ := inv_nonneg.2 (by linarith)
  rw [hd1]
  refine ⟨mul_nonneg hinv0 hs1.le, ?_⟩
  have ha0 : 0 ≤ a := by linarith
  calc a * ((t1 (chiTilde P c a))⁻¹ * sj1 P c t1 a) = (t1 (chiTilde P c a))⁻¹ * (a * sj1 P c t1 a) := by ring
    _ ≤ 2 * (Cc * (2 / 5)) := mul_le_mul hinv hsj (mul_nonneg ha0 hs1.le) (by norm_num)
    _ = _ := by ring

/-- Increment of the taper over `[n - m, n + m]`. -/
theorem chiTilde_incr (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ (n m : ℕ), 2 ≤ n → 2 * m ≤ n → n + m ≤ 2 * Nsplit P c →
      |chiTilde P c ((n : ℝ) + m) - chiTilde P c n| ≤ K * m / n ∧
      |chiTilde P c ((n : ℝ) - m) - chiTilde P c n| ≤ K * m / n := by
  obtain ⟨Cd, c1d, hCd, hc1d, hd⟩ := chiTilde_deriv_bound P hν
  obtain ⟨C0, c1s, hc1s, hs⟩ := chiTilde_scaleHyp P hν
  refine ⟨2 * Cd, max c1d c1s, by positivity, hc1d.trans (le_max_left _ _), fun c hc n m hn hmn hnN => ?_⟩
  have hcd : c1d ≤ c := (le_max_left _ _).trans hc
  have hsc := hs c ((le_max_right _ _).trans hc)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmn' : 2 * (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hnN' : (n : ℝ) + m ≤ 2 * (Nsplit P c : ℝ) := by exact_mod_cast hnN
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  -- derivative bound `χ̃'(a) ≤ 2 C_d / n` on `[n - m, n + m]`
  have hder : ∀ a ∈ Icc ((n : ℝ) - m) ((n : ℝ) + m), ‖deriv (chiTilde P c) a‖ ≤ 2 * Cd / n := by
    intro a ha
    have ha1 : (n : ℝ) / 2 ≤ a := by linarith [ha.1]
    have ha1' : 1 ≤ a := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    obtain ⟨h0, h1⟩ := hd c hcd a ha1' (by linarith [ha.2])
    rw [Real.norm_eq_abs, abs_of_nonneg h0, le_div_iff₀ hn0]
    have ha0 : 0 < a := by linarith
    have : a * deriv (chiTilde P c) a ≤ Cd := h1
    nlinarith [mul_le_mul_of_nonneg_right ha1 h0]
  have hsub : ∀ a ∈ Icc ((n : ℝ) - m) ((n : ℝ) + m), 1 ≤ a := fun a ha => by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [ha.1]
  have hk : ∀ x ∈ Icc ((n : ℝ) - m) ((n : ℝ) + m), ∀ y ∈ Icc ((n : ℝ) - m) ((n : ℝ) + m),
      ‖chiTilde P c y - chiTilde P c x‖ ≤ 2 * Cd / n * ‖y - x‖ := fun x hx y hy =>
    (convex_Icc ((n : ℝ) - m) ((n : ℝ) + m)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := chiTilde P c) (f' := deriv (chiTilde P c)) (C := 2 * Cd / n)
      (fun a ha => (hsc.d0 a (hsub a ha)).hasDerivWithinAt) hder hx hy
  have e1 : ∀ y ∈ Icc ((n : ℝ) - m) ((n : ℝ) + m), ‖chiTilde P c y - chiTilde P c n‖ ≤ 2 * Cd / n * m := by
    intro y hy
    have hnm : (n : ℝ) ∈ Icc ((n : ℝ) - m) ((n : ℝ) + m) := ⟨by linarith, by linarith⟩
    have := hk _ hnm _ hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    rw [Real.norm_eq_abs]
    refine this.trans ?_
    have : |y - n| ≤ m := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hmain : ∀ y ∈ Icc ((n : ℝ) - m) ((n : ℝ) + m), |chiTilde P c y - chiTilde P c n| ≤ 2 * Cd * m / n := by
    intro y hy
    have := e1 y hy
    rw [Real.norm_eq_abs] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  exact ⟨hmain _ ⟨by linarith, le_rfl⟩, hmain _ ⟨le_rfl, by linarith⟩⟩

/-- **`γ` on the sites** (E7.8b (b)): with `γ(a) = Γ_x(χ̃(a))`, `x ∈ [ξ_* - ρ, ξ_* + 1]`, `2 ≤ n`, `2m ≤ n`, `n + m ≤ 2N`:
`|γ(n)| ≤ M λ` and `|γ(n ± m) - γ(n)| ≤ M λ m/n`. -/
theorem gamma_sites (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ ρ M c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < M ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ x ∈ Icc (xiStar - ρ) (xiStar + 1), ∀ (n m : ℕ), 2 ≤ n → 2 * m ≤ n → n + m ≤ 2 * Nsplit P c →
      |Gam (tauHat P c) (deriv (tauHat P c)) (deriv (deriv (tauHat P c))) (lam c) x (chiTilde P c n)| ≤ M * lam c ∧
      |Gam (tauHat P c) (deriv (tauHat P c)) (deriv (deriv (tauHat P c))) (lam c) x (chiTilde P c ((n : ℝ) + m)) -
        Gam (tauHat P c) (deriv (tauHat P c)) (deriv (deriv (tauHat P c))) (lam c) x (chiTilde P c n)| ≤
          M * lam c * m / n ∧
      |Gam (tauHat P c) (deriv (tauHat P c)) (deriv (deriv (tauHat P c))) (lam c) x (chiTilde P c ((n : ℝ) - m)) -
        Gam (tauHat P c) (deriv (tauHat P c)) (deriv (deriv (tauHat P c))) (lam c) x (chiTilde P c n)| ≤
          M * lam c * m / n := by
  obtain ⟨ρ, Mg, c1g, hρ, hρξ, hMg, hc1g, hg⟩ := gamma_win P
  obtain ⟨K, c1i, hK, hc1i, hi⟩ := chiTilde_incr P hν
  obtain ⟨B, Kw, hB, hKw, c1t, hc1t, htd⟩ := tilde_derivs P hν
  have hν0 := P.ν0_pos
  refine ⟨ρ, Mg * (K + 1), max (max c1g c1i) (max c1t (2 / P.ν0)), hρ, hρξ, by positivity,
    le_trans hc1g ((le_max_left _ _).trans (le_max_left _ _)), fun c hc x hx n m hn hmn hnN => ?_⟩
  have hcg : c1g ≤ c := (le_max_left _ _).trans (le_max_left _ _) |>.trans hc
  have hci : c1i ≤ c := (le_max_right _ _).trans (le_max_left _ _) |>.trans hc
  have hct : c1t ≤ c := (le_max_left _ _).trans (le_max_right _ _) |>.trans hc
  have hcN : 2 / P.ν0 ≤ c := (le_max_right _ _).trans (le_max_right _ _) |>.trans hc
  have hc0 : 0 < c := by linarith [hc1t]
  obtain ⟨t1, t2, t3, -, -, hchi⟩ := htd c hct
  have hlam : 0 ≤ lam c := (lam_pos7 hc0).le
  have hmem : ∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P c : ℝ) → chiTilde P c a ∈ Icc (xiStar - ρ) (xiStar + 1) := by
    intro a ha ha2
    obtain ⟨h1, h2, -⟩ := hchi a ha ha2
    refine ⟨?_, h2⟩
    have : 0 < Kw / c := by positivity
    linarith
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hmn' : 2 * (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hnN' : (n : ℝ) + m ≤ 2 * (Nsplit P c : ℝ) := by exact_mod_cast hnN
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨hI1, hI2⟩ := hi c hci n m hn hmn hnN
  have hyn := hmem n (by linarith) (by linarith)
  have hyp := hmem ((n : ℝ) + m) (by linarith) hnN'
  have hym := hmem ((n : ℝ) - m) (by linarith) (by linarith)
  have hn0 : (0 : ℝ) < n := by linarith
  have hMK : Mg * (K + 1) * lam c * m / n = Mg * lam c * (K * m / n) + Mg * lam c * (m / n) := by
    field_simp
  have hmn0 : 0 ≤ (m : ℝ) / n := by positivity
  refine ⟨?_, ?_, ?_⟩
  · refine ((hg c hcg x hx _ hyn _ hyn).1).trans ?_
    nlinarith [mul_nonneg hMg.le hlam, mul_nonneg (mul_nonneg hMg.le hK) hlam]
  · refine ((hg c hcg x hx _ hyp _ hyn).2).trans ?_
    have h1 := mul_le_mul_of_nonneg_left hI1 (mul_nonneg hMg.le hlam)
    rw [hMK]; nlinarith [mul_nonneg (mul_nonneg hMg.le hlam) hmn0]
  · refine ((hg c hcg x hx _ hym _ hyn).2).trans ?_
    have h1 := mul_le_mul_of_nonneg_left hI2 (mul_nonneg hMg.le hlam)
    rw [hMK]; nlinarith [mul_nonneg (mul_nonneg hMg.le hlam) hmn0]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chiTilde_deriv_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chiTilde_deriv_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chiTilde_incr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chiTilde_incr

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.gamma_sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gamma_sites

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem chiTilde_deriv_boundOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ Cd c1 : ℝ, 0 ≤ Cd ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P c : ℝ) →
      0 ≤ deriv (chiTildeOf D P c) a ∧ a * deriv (chiTildeOf D P c) a ≤ Cd := by
  obtain ⟨B, Kw, hB, hKw, c1t, hc1t, htd⟩ := tilde_derivsOf D P hν
  obtain ⟨L, Cc, hL, hCc, c1S, hc1S, hS⟩ := S_sizesOf D P hB hKw
  have hν0 := P.ν0_pos
  have hk := kTip_pos
  refine ⟨2 * Cc * (2 / 5), max (max c1t c1S) (2 / P.ν0), by positivity, le_trans hc1t
    ((le_max_left _ _).trans (le_max_left _ _)), fun c hc a ha ha2 => ?_⟩
  have hct : c1t ≤ c := (le_max_left _ _).trans (le_max_left _ _) |>.trans hc
  have hcS : c1S ≤ c := (le_max_right _ _).trans (le_max_left _ _) |>.trans hc
  have hcN : 2 / P.ν0 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith [hc1t]
  obtain ⟨t1, t2, t3, -, hT, hchi⟩ := htd c hct
  obtain ⟨hcl, hcu, -, hd1, -, -⟩ := hchi a ha ha2
  have hNle : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hac : a ≤ kTip / 4 * c := by nlinarith only [ha2, hNle, hν, hc0, hk]
  obtain ⟨hs1, -, hs2, -, -⟩ := hS c hcS t1 t2 t3 hT a ha hac
  have ht1 := (hT _ hcl hcu).1
  have hε := epsA_le hc0 (by linarith : 0 < a) hac
  have hsj : a * sj1Of D P c t1 a ≤ Cc * (2 / 5) := by
    calc _ ≤ Cc * epsA c a := hs2
      _ ≤ _ := mul_le_mul_of_nonneg_left hε hCc.le
  have hinv : (t1 (chiTildeOf D P c a))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hinv0 : 0 ≤ (t1 (chiTildeOf D P c a))⁻¹ := inv_nonneg.2 (by linarith)
  rw [hd1]
  refine ⟨mul_nonneg hinv0 hs1.le, ?_⟩
  have ha0 : 0 ≤ a := by linarith
  calc a * ((t1 (chiTildeOf D P c a))⁻¹ * sj1Of D P c t1 a) = (t1 (chiTildeOf D P c a))⁻¹ * (a * sj1Of D P c t1 a) := by ring
    _ ≤ 2 * (Cc * (2 / 5)) := mul_le_mul hinv hsj (mul_nonneg ha0 hs1.le) (by norm_num)
    _ = _ := by ring


/-- Increment of the taper over `[n - m, n + m]`. -/
theorem chiTilde_incrOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ (n m : ℕ), 2 ≤ n → 2 * m ≤ n → n + m ≤ 2 * Nsplit P c →
      |chiTildeOf D P c ((n : ℝ) + m) - chiTildeOf D P c n| ≤ K * m / n ∧
      |chiTildeOf D P c ((n : ℝ) - m) - chiTildeOf D P c n| ≤ K * m / n := by
  obtain ⟨Cd, c1d, hCd, hc1d, hd⟩ := chiTilde_deriv_boundOf D P hν
  obtain ⟨C0, c1s, hc1s, hs⟩ := chiTildeOf_scaleHyp D P hν
  refine ⟨2 * Cd, max c1d c1s, by positivity, hc1d.trans (le_max_left _ _), fun c hc n m hn hmn hnN => ?_⟩
  have hcd : c1d ≤ c := (le_max_left _ _).trans hc
  have hsc := hs c ((le_max_right _ _).trans hc)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmn' : 2 * (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hnN' : (n : ℝ) + m ≤ 2 * (Nsplit P c : ℝ) := by exact_mod_cast hnN
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  -- derivative bound `χ̃'(a) ≤ 2 C_d / n` on `[n - m, n + m]`
  have hder : ∀ a ∈ Icc ((n : ℝ) - m) ((n : ℝ) + m), ‖deriv (chiTildeOf D P c) a‖ ≤ 2 * Cd / n := by
    intro a ha
    have ha1 : (n : ℝ) / 2 ≤ a := by linarith [ha.1]
    have ha1' : 1 ≤ a := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    obtain ⟨h0, h1⟩ := hd c hcd a ha1' (by linarith [ha.2])
    rw [Real.norm_eq_abs, abs_of_nonneg h0, le_div_iff₀ hn0]
    have ha0 : 0 < a := by linarith
    have : a * deriv (chiTildeOf D P c) a ≤ Cd := h1
    nlinarith [mul_le_mul_of_nonneg_right ha1 h0]
  have hsub : ∀ a ∈ Icc ((n : ℝ) - m) ((n : ℝ) + m), 1 ≤ a := fun a ha => by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [ha.1]
  have hk : ∀ x ∈ Icc ((n : ℝ) - m) ((n : ℝ) + m), ∀ y ∈ Icc ((n : ℝ) - m) ((n : ℝ) + m),
      ‖chiTildeOf D P c y - chiTildeOf D P c x‖ ≤ 2 * Cd / n * ‖y - x‖ := fun x hx y hy =>
    (convex_Icc ((n : ℝ) - m) ((n : ℝ) + m)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := chiTildeOf D P c) (f' := deriv (chiTildeOf D P c)) (C := 2 * Cd / n)
      (fun a ha => (hsc.d0 a (hsub a ha)).hasDerivWithinAt) hder hx hy
  have e1 : ∀ y ∈ Icc ((n : ℝ) - m) ((n : ℝ) + m), ‖chiTildeOf D P c y - chiTildeOf D P c n‖ ≤ 2 * Cd / n * m := by
    intro y hy
    have hnm : (n : ℝ) ∈ Icc ((n : ℝ) - m) ((n : ℝ) + m) := ⟨by linarith, by linarith⟩
    have := hk _ hnm _ hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    rw [Real.norm_eq_abs]
    refine this.trans ?_
    have : |y - n| ≤ m := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hmain : ∀ y ∈ Icc ((n : ℝ) - m) ((n : ℝ) + m), |chiTildeOf D P c y - chiTildeOf D P c n| ≤ 2 * Cd * m / n := by
    intro y hy
    have := e1 y hy
    rw [Real.norm_eq_abs] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  exact ⟨hmain _ ⟨by linarith, le_rfl⟩, hmain _ ⟨le_rfl, by linarith⟩⟩


/-- **`γ` on the sites** (E7.8b (b)): with `γ(a) = Γ_x(χ̃(a))`, `x ∈ [ξ_* - ρ, ξ_* + 1]`, `2 ≤ n`, `2m ≤ n`, `n + m ≤ 2N`:
`|γ(n)| ≤ M λ` and `|γ(n ± m) - γ(n)| ≤ M λ m/n`. -/
theorem gamma_sitesOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ ρ M c1 : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 < M ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ x ∈ Icc (xiStar - ρ) (xiStar + 1), ∀ (n m : ℕ), 2 ≤ n → 2 * m ≤ n → n + m ≤ 2 * Nsplit P c →
      |Gam (tauHatOf D P c) (deriv (tauHatOf D P c)) (deriv (deriv (tauHatOf D P c))) (lam c) x (chiTildeOf D P c n)| ≤ M * lam c ∧
      |Gam (tauHatOf D P c) (deriv (tauHatOf D P c)) (deriv (deriv (tauHatOf D P c))) (lam c) x (chiTildeOf D P c ((n : ℝ) + m)) -
        Gam (tauHatOf D P c) (deriv (tauHatOf D P c)) (deriv (deriv (tauHatOf D P c))) (lam c) x (chiTildeOf D P c n)| ≤
          M * lam c * m / n ∧
      |Gam (tauHatOf D P c) (deriv (tauHatOf D P c)) (deriv (deriv (tauHatOf D P c))) (lam c) x (chiTildeOf D P c ((n : ℝ) - m)) -
        Gam (tauHatOf D P c) (deriv (tauHatOf D P c)) (deriv (deriv (tauHatOf D P c))) (lam c) x (chiTildeOf D P c n)| ≤
          M * lam c * m / n := by
  obtain ⟨ρ, Mg, c1g, hρ, hρξ, hMg, hc1g, hg⟩ := gamma_winOf D P
  obtain ⟨K, c1i, hK, hc1i, hi⟩ := chiTilde_incrOf D P hν
  obtain ⟨B, Kw, hB, hKw, c1t, hc1t, htd⟩ := tilde_derivsOf D P hν
  have hν0 := P.ν0_pos
  refine ⟨ρ, Mg * (K + 1), max (max c1g c1i) (max c1t (2 / P.ν0)), hρ, hρξ, by positivity,
    le_trans hc1g ((le_max_left _ _).trans (le_max_left _ _)), fun c hc x hx n m hn hmn hnN => ?_⟩
  have hcg : c1g ≤ c := (le_max_left _ _).trans (le_max_left _ _) |>.trans hc
  have hci : c1i ≤ c := (le_max_right _ _).trans (le_max_left _ _) |>.trans hc
  have hct : c1t ≤ c := (le_max_left _ _).trans (le_max_right _ _) |>.trans hc
  have hcN : 2 / P.ν0 ≤ c := (le_max_right _ _).trans (le_max_right _ _) |>.trans hc
  have hc0 : 0 < c := by linarith [hc1t]
  obtain ⟨t1, t2, t3, -, -, hchi⟩ := htd c hct
  have hlam : 0 ≤ lam c := (lam_pos7 hc0).le
  have hmem : ∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P c : ℝ) → chiTildeOf D P c a ∈ Icc (xiStar - ρ) (xiStar + 1) := by
    intro a ha ha2
    obtain ⟨h1, h2, -⟩ := hchi a ha ha2
    refine ⟨?_, h2⟩
    have : 0 < Kw / c := by positivity
    linarith
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hmn' : 2 * (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hnN' : (n : ℝ) + m ≤ 2 * (Nsplit P c : ℝ) := by exact_mod_cast hnN
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨hI1, hI2⟩ := hi c hci n m hn hmn hnN
  have hyn := hmem n (by linarith) (by linarith)
  have hyp := hmem ((n : ℝ) + m) (by linarith) hnN'
  have hym := hmem ((n : ℝ) - m) (by linarith) (by linarith)
  have hn0 : (0 : ℝ) < n := by linarith
  have hMK : Mg * (K + 1) * lam c * m / n = Mg * lam c * (K * m / n) + Mg * lam c * (m / n) := by
    field_simp
  have hmn0 : 0 ≤ (m : ℝ) / n := by positivity
  refine ⟨?_, ?_, ?_⟩
  · refine ((hg c hcg x hx _ hyn _ hyn).1).trans ?_
    nlinarith [mul_nonneg hMg.le hlam, mul_nonneg (mul_nonneg hMg.le hK) hlam]
  · refine ((hg c hcg x hx _ hyp _ hyn).2).trans ?_
    have h1 := mul_le_mul_of_nonneg_left hI1 (mul_nonneg hMg.le hlam)
    rw [hMK]; nlinarith [mul_nonneg (mul_nonneg hMg.le hlam) hmn0]
  · refine ((hg c hcg x hx _ hym _ hyn).2).trans ?_
    have h1 := mul_le_mul_of_nonneg_left hI2 (mul_nonneg hMg.le hlam)
    rw [hMK]; nlinarith [mul_nonneg (mul_nonneg hMg.le hlam) hmn0]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chiTilde_deriv_boundOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chiTilde_deriv_boundOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chiTilde_incrOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chiTilde_incrOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.gamma_sitesOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gamma_sitesOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
