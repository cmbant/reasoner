module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Shell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8VacB
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8vi

/-!
# FIVE-U package E8, part 13: clause (ii), the vacuum integral

`e8cl2 : UniformEstBuf E8Cl2`: `Re W` is integrable and
`|∫ Re W + d - ∑_{2 ≤ n ≤ 2N} Π_n(0)| ≤ C (|d| (λ + c^{-1} log c) + c^{-7/3})`.

`vac_decomp` (exact Lemma V decomposition) gives `(x_1 + d) + ∑_{n > 2N} Π_n(0) - d ∑_{n ≥ 2} Π_n(0)/(a_1 - a_n)`; the three
pieces are bounded by `x1_close` (`≤ C |d| λ`), `pi0_tail_sum` (`≤ C N^{-7/3}`) and `pi0_div_sum` (`≤ C λ`), the latter two from
`Π_n(0) ≤ C_T ((a_n - u_n)² + ε_n²)/(a_1 - a_n)` with `C_T` the uniform bound for the tail omitting `n`
(`airyProdTailExcept_le_unif`).  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Window
  FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.Upper.Comb

/-- **`E8` (ii) over `D : UpperDatum`**: the vacuum integral. -/
theorem e8cl2Of (D : OuterStrip.UpperDatum) : UniformEstBuf (E8Cl2Of D) := by
  have h : UniformEst fun rs C P c d => E8Cl2Of D rs C 0 P c d := by
    obtain ⟨r0, hr0, hS⟩ := site_dataOf D
    refine ⟨r0, hr0, fun rs hrs hrs' => ?_⟩
    obtain ⟨R, hR, hRP⟩ := hS rs hrs hrs'
    refine ⟨R, hR, fun P0 hP0 => ?_⟩
    obtain ⟨Cs, hCs, hP⟩ := hRP P0 hP0
    obtain ⟨C0, hC0, hZ⟩ := deltaWKB_le_exists
    obtain ⟨Z, hZ0, hZs⟩ := sum_rpow_le
    have hCs0 : 0 ≤ Cs := by linarith
    have hν := P0.ν0_pos
    have hkt := kTip_pos
    set Kr : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * (P0.ν0 / kTip) ^ (2 / 3 : ℝ) with hKr
    have hKr0 : 0 ≤ Kr := by positivity
    set C_H : ℝ := (Cs * Kr + C0) + (Cs * Kr + 1) with hCH
    have hCH0 : 0 < C_H := by have := mul_nonneg hCs0 hKr0; positivity
    obtain ⟨CT, hCT, hTT⟩ := airyProdTailExcept_le_unif 1 hCH0
    set Cp : ℝ := 3 * Cs + 2 * (Cs ^ 2 + Cs) with hCp
    have hCp0 : 0 ≤ Cp := by positivity
    set Z0 : ℝ := ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) ^ (-(4 / 3) : ℝ) with hZ0def
    have hZ00 : 0 ≤ Z0 := tsum_nonneg fun m => by positivity
    set K1 : ℝ := CT * (Cs ^ 2 + Cs) * (10 / 9) ^ 2 * Z0 with hK1
    have hK10 : 0 ≤ K1 := by positivity
    set A : ℝ := CT * C0 ^ 2 * (10 / 9) with hA
    have hA0 : 0 ≤ A := by positivity
    set K2 : ℝ := 2 * A * P0.ν0 ^ (-(7 / 3) : ℝ) with hK2
    have hK20 : 0 ≤ K2 := by positivity
    refine ⟨max 1 (max (2 * Cp * Z + K1) K2), le_max_left _ _, fun P hPP hRok => ?_⟩
    intro Dv hD
    obtain ⟨c0', hP1c⟩ := hP P hPP hRok Dv hD
    obtain ⟨cl, hcl1, hcl⟩ := lam_le_of_large (ε := 1 / (2 * (Cp * Z + 1))) (by positivity)
    subst hPP
    refine ⟨max c0' (max cl (max 1 (2 / P.ν0))), fun c hc d hd => ?_⟩
    simp only [max_le_iff] at hc
    obtain ⟨hcc0, hcl', hc1, hcν⟩ := hc
    have hc0 : 0 < c := by linarith
    have hν0 := P.ν0_pos
    have h2c : 2 ≤ P.ν0 * c := by
      have := (div_le_iff₀ hν0).mp hcν
      linarith only [this]
    have hlam0 := lam_pos' hc0
    have hlam1 : lam c ≤ 1 := by
      refine (hcl c hcl').trans ?_
      rw [div_le_one (by positivity)]
      nlinarith only [mul_nonneg hCp0 hZ0]
    obtain ⟨hδ, hε⟩ := hP1c c hcc0 d hd
    have hsu := sites_unifOf D P hc0 hCs0 hC0.le (fun k hk => hZ k hk) hδ hε
    have hT : ∀ n : ℕ, 2 ≤ n → ∀ T : ℝ,
        airyProdTailExcept 1 n (uSiteOf D.toOuterTipDatum P.toCutoffParams c) (epsUOf D P c)
          (airyZero n : ℂ) = (T : ℂ) → T ≤ CT := fun n hn T hT' =>
      hTT (uSiteOf D.toOuterTipDatum P.toCutoffParams c) (epsUOf D P c) hsu n (by omega) T hT'
    have hfl : (P.ν0 * c) - 1 < (Nsplit P.toCutoffParams c : ℝ) := by
      have h := Nat.lt_floor_add_one (P.ν0 * c)
      have e : (Nsplit P.toCutoffParams c : ℝ) = (⌊P.ν0 * c⌋₊ : ℝ) := rfl
      linarith only [h, e]
    have hN1 : 1 ≤ Nsplit P.toCutoffParams c := by
      have : (1 : ℝ) < (Nsplit P.toCutoffParams c : ℝ) := by linarith only [hfl, h2c]
      exact_mod_cast this.le
    have h2N : P.ν0 * c ≤ ((2 * Nsplit P.toCutoffParams c : ℕ) : ℝ) := by
      push_cast; linarith only [hfl, h2c]
    obtain ⟨hint, hsq, hsqg, heq⟩ := vac_decompOf D P c d hN1
    refine ⟨hint, ?_⟩
    have hx1 := x1_closeOf D P (d := d) hCs0 hZ0 hZs hlam0 (hcl c hcl') hδ hε
    have hS := pi0_div_sumOf D P hCs0 hCT.le hlam0.le hlam1 hδ hε hT hsqg
    have hS0 : 0 ≤ ∑' m : ℕ, Pi0Of D P c (m + 2) / (airyZero 1 - airyZero (m + 2)) :=
      tsum_nonneg fun m => div_nonneg (pi0_nonnegOf D P c (m + 2) (by omega))
        (by have := airyZero_lt_of_lt (n := 1) (m := m + 2) le_rfl (by omega); linarith)
    have hTl := pi0_tail_sumOf D P hCT.le (fun k hk => hZ k hk) hT hN1
    have hTl0 : 0 ≤ ∑' m : ℕ, Pi0Of D P c (2 * Nsplit P.toCutoffParams c + 1 + m) :=
      tsum_nonneg fun m => pi0_nonnegOf D P c _ (by omega)
    have hpow : ((2 * Nsplit P.toCutoffParams c : ℕ) : ℝ) ^ (-(7 / 3) : ℝ) ≤
        P.ν0 ^ (-(7 / 3) : ℝ) * c ^ (-(7 / 3) : ℝ) := by
      rw [← Real.mul_rpow hν0.le hc0.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) h2N (by norm_num)
    have hT2 : ∑' m : ℕ, Pi0Of D P c (2 * Nsplit P.toCutoffParams c + 1 + m) ≤ K2 * c ^ (-(7 / 3) : ℝ) := by
      refine hTl.trans ?_
      calc 2 * A * ((2 * Nsplit P.toCutoffParams c : ℕ) : ℝ) ^ (-(7 / 3) : ℝ)
          ≤ 2 * A * (P.ν0 ^ (-(7 / 3) : ℝ) * c ^ (-(7 / 3) : ℝ)) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = K2 * c ^ (-(7 / 3) : ℝ) := by rw [hK2]; ring
    have hcT : 0 ≤ c ^ (-(7 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
    have ht : 0 ≤ c⁻¹ * Real.log c := mul_nonneg (inv_nonneg.mpr hc0.le) (Real.log_nonneg hc1)
    set Mx : ℝ := max 1 (max (2 * Cp * Z + K1) K2) with hMx
    have hM1 : 2 * Cp * Z + K1 ≤ Mx := (le_max_left _ _).trans (le_max_right _ _)
    have hM2 : K2 ≤ Mx := (le_max_right _ _).trans (le_max_right _ _)
    have hdl : 0 ≤ |d| * lam c := mul_nonneg (abs_nonneg d) hlam0.le
    have hdl2 : |d| * lam c ≤ |d| * (lam c + c⁻¹ * Real.log c) :=
      mul_le_mul_of_nonneg_left (by linarith only [ht]) (abs_nonneg d)
    rw [heq]
    have e : ∀ x y z : ℝ, |x + y - d * z| ≤ |x| + |y| + |d| * |z| := fun x y z => by
      calc |x + y - d * z| ≤ |x + y| + |d * z| := abs_sub _ _
        _ ≤ |x| + |y| + |d| * |z| := by rw [abs_mul]; linarith [abs_add_le x y]
    refine (e _ _ _).trans ?_
    rw [abs_of_nonneg hTl0, abs_of_nonneg hS0]
    have hd1 : |d| * ∑' m : ℕ, Pi0Of D P c (m + 2) / (airyZero 1 - airyZero (m + 2)) ≤ |d| * (K1 * lam c) :=
      mul_le_mul_of_nonneg_left hS (abs_nonneg d)
    calc _ ≤ (2 * Cp * Z) * (|d| * lam c) + K2 * c ^ (-(7 / 3) : ℝ) + |d| * (K1 * lam c) := by
          linarith only [hx1, hT2, hd1]
      _ = (2 * Cp * Z + K1) * (|d| * lam c) + K2 * c ^ (-(7 / 3) : ℝ) := by ring
      _ ≤ Mx * (|d| * (lam c + c⁻¹ * Real.log c)) + Mx * c ^ (-(7 / 3) : ℝ) := by
          have a1 : (2 * Cp * Z + K1) * (|d| * lam c) ≤ Mx * (|d| * (lam c + c⁻¹ * Real.log c)) :=
            mul_le_mul hM1 hdl2 hdl ((le_max_left _ _).trans' zero_le_one)
          have a2 : K2 * c ^ (-(7 / 3) : ℝ) ≤ Mx * c ^ (-(7 / 3) : ℝ) := mul_le_mul_of_nonneg_right hM2 hcT
          linarith only [a1, a2]
      _ = _ := by ring
  exact UniformEst.toBuf h

/-- Virasoro specialisation of `e8cl2Of`. -/
theorem e8cl2_of_virasoro (h : UniformEstBuf (E8Cl2Of OuterStrip.virasoroUpperDatum)) : UniformEstBuf E8Cl2 := by
  obtain ⟨r0, hr0, hS⟩ := h
  have hkt := kTip_pos
  refine ⟨r0, hr0, fun rs hrs hrs' => ?_⟩
  obtain ⟨R, hR, hRP⟩ := hS rs hrs hrs'
  refine ⟨{ R with ν0max := min R.ν0max (kTip / 10) }, lt_min hR (by positivity), fun P0 hP0 => ?_⟩
  have hok0 : R.ok0 P0 := ⟨hP0.1.trans (min_le_left _ _), hP0.2⟩
  have hν : P0.ν0 ≤ kTip / 10 := hP0.1.trans (min_le_right _ _)
  obtain ⟨C, hC, hP⟩ := hRP P0 hok0
  obtain ⟨cv, -, hvir⟩ := wtipOf_virasoro_eventually P0 hν
  refine ⟨C, hC, fun P hPP hRok => ?_⟩
  obtain ⟨C', hC', hD⟩ := hP P hPP ⟨hPP ▸ hok0, hRok.2.1, hRok.2.2⟩
  refine ⟨C', hC', fun Dv hDv => ?_⟩
  obtain ⟨c0', hP1c⟩ := hD Dv hDv
  refine ⟨max c0' cv, fun c hc d hd => ?_⟩
  have h1 := hP1c c ((le_max_left _ _).trans hc) d hd
  obtain ⟨-, -, hW, hPi, -, -⟩ := hvir c ((le_max_right _ _).trans hc)
  simpa only [E8Cl2Of, E8Cl2, hW P hPP d, hPi P hPP] using h1

/-- **`E8` (ii)**: the vacuum integral. -/
theorem e8cl2 : UniformEstBuf E8Cl2 := e8cl2_of_virasoro (e8cl2Of OuterStrip.virasoroUpperDatum)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.e8cl2Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8cl2Of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.e8cl2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8cl2

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
