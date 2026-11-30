module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Factor

/-!
# FIVE-U package E8, part 6: the amendment clause `E8vi` (first sample of the tapered Airy product)

`e8vi : E8vi` (unconditional, from the proved `E1`).  `W_D^tip(a_1; d) = -Ai'(a_1)² d R_1`
(`first_sample_close`), `R_1 = ∏_{k ≥ 2} ((a_1 - u_k)² + ε_{k,u}²)/(a_1 - a_k)²`, and every factor satisfies
`|p_k - 1| ≤ C λ k^{-4/3}` (`factor_close`, from the site shifts `|a_k - u_k| ≤ K λ k^{-2/3}` (`site_shift_bound`) and the widths
`ε_{k,u}² ≤ K λ` (`eps_sq_bound`)).  Hence `|R_1 - 1| ≤ e^{S} - 1 ≤ 2 S` with `S = C Z λ`, i.e. the stated `C |d| λ`
(which is `≤ C |d| (λ + c'^{-1} log c')`).  The constants depend only on `(r_*, ν_0, K_δ)`: they come from `E1`'s `C_1`
and the `P_0`-level constants of `tilde_derivs`, `chiSh_sizes`, `site_shift_bound`.  The `E1` range is restricted to
`ν_0 ≤ k_tip/10` (needed by `tilde_derivs`).  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Window
  FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.Upper.Comb

/-- **`E8vi`: the first sample of the tapered Airy product** (`|W_D^tip(a_1; d)/Ai'(a_1)² + d| ≤ C |d| (λ + c'^{-1} log c')`). -/
theorem e8vi : E8vi := by
  obtain ⟨r0, hr0, hE⟩ := e1
  refine ⟨r0, hr0, fun rs hrs hrs' => ?_⟩
  obtain ⟨R1, hR1, hR1P⟩ := hE rs hrs hrs'
  have hkt := kTip_pos
  refine ⟨{ R1 with ν0max := min R1.ν0max (kTip / 10) }, lt_min hR1 (by positivity), fun P0 hP0 => ?_⟩
  have hok0 : R1.ok0 P0 := ⟨hP0.1.trans (min_le_left _ _), hP0.2⟩
  have hν : P0.ν0 ≤ kTip / 10 := hP0.1.trans (min_le_right _ _)
  obtain ⟨C1, hC1, hP1⟩ := hR1P P0 hok0
  obtain ⟨B, Kw, hB1, hKw, c1t, hc1t, htd⟩ := tilde_derivs P0 hν
  obtain ⟨Ks, hKs, c1s, hc1s, hsz⟩ := chiSh_sizes P0
  obtain ⟨Kd, hKd0, hKd⟩ := site_shift_bound P0 C1
  obtain ⟨Z, hZ0, hZ⟩ := sum_rpow_le
  have hC10 : 0 ≤ C1 := by linarith
  have hB0 : 0 ≤ B := by linarith
  set Ke : ℝ := kappaComb ^ 2 * B ^ 2 * C1 ^ 2 * (25 / 4) * C1 with hKe
  have hKe0 : 0 ≤ Ke := by positivity
  set Cp : ℝ := 3 * Kd + 2 * (Kd ^ 2 + Ke) with hCp
  have hCp0 : 0 ≤ Cp := by positivity
  refine ⟨max 1 (2 * Cp * Z), le_max_left _ _, fun P hPP hR => ?_⟩
  subst hPP
  have hR1ok : R1.ok P := ⟨hok0, hR.2.1, hR.2.2⟩
  intro D hD
  obtain ⟨c0', hP1c⟩ := hP1 P rfl hR1ok D hD
  obtain ⟨cl, hcl1, hcl⟩ := lam_le_of_large (ε := 1 / (2 * (Cp * Z + 1))) (by positivity)
  refine ⟨max c0' (max c1t (max c1s (max cl (2 / P.ν0)))), fun c hc d hd => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hcc0, hct, hcs, hcl', hcν⟩ := hc
  have hc1 : 1 ≤ c := hcl1.trans hcl'
  have hc0 : 0 < c := by linarith
  have hν0 := P.ν0_pos
  have h2c : 2 ≤ P.ν0 * c := by
    have := (div_le_iff₀ hν0).mp hcν
    linarith only [this]
  have hlam0 := lam_pos' hc0
  have hlam : lam c ≤ 1 / (2 * (Cp * Z + 1)) := hcl c hcl'
  have hlam1 : lam c ≤ 1 := by
    refine hlam.trans ?_
    rw [div_le_one (by positivity)]
    nlinarith only [mul_nonneg hCp0 hZ0]
  have hS := hP1c c hcc0 d hd
  dsimp only at hS
  obtain ⟨hq, -, -, hspace, -, -, -, -, hhts, hη1, hη2, -⟩ := hS
  obtain ⟨t1, t2, t3, hch, hwin, hat⟩ := htd c hct
  have hN2 : ∀ k : ℕ, k ≤ 2 * Nsplit P.toCutoffParams c → (k : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by
    intro k hk; exact_mod_cast hk
  have htilde : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
      tauHat P.toCutoffParams c (chiTilde P.toCutoffParams c (k : ℝ)) = Sfun P.toCutoffParams c (k : ℝ) :=
    fun k hk hk2 => (hat (k : ℝ) (by exact_mod_cast hk) (hN2 k hk2)).2.2.1
  have hδ := hKd hc0 h2c (fun k hk hk4 => (hspace k hk hk4).2.2) htilde
  have hkN : ∀ k : ℕ, k ≤ 2 * Nsplit P.toCutoffParams c → (k : ℝ) ≤ kTip / 4 * c := by
    intro k hk
    have h1 : ((Nsplit P.toCutoffParams c : ℕ) : ℝ) ≤ P.ν0 * c :=
      Nat.floor_le (by positivity)
    have h2 : (k : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := hN2 k hk
    have h3 : P.ν0 * c ≤ kTip / 10 * c := mul_le_mul_of_nonneg_right hν hc0.le
    nlinarith only [h1, h2, h3, mul_pos hkt hc0]
  have hε := fun k hk => eps_sq_bound P hc0 (B := B) (C5 := C1) (Ce := C1) hC10
    (fun k hk hk2 => by
      have hx := hat (k : ℝ) (by exact_mod_cast (by omega : 1 ≤ k)) (hN2 k hk2)
      have hxi : xiStar < chiTilde P.toCutoffParams c (k : ℝ) := by
        have : 0 < Kw / c := by positivity
        linarith [hx.1]
      have hd : HasDerivAt (sigmaHat P.toCutoffParams c) (t1 (chiTilde P.toCutoffParams c (k : ℝ)) / lam c)
          (chiTilde P.toCutoffParams c (k : ℝ)) :=
        (hch _ hxi).1.div_const (lam c)
      rw [hd.deriv, abs_div, abs_of_pos hlam0]
      exact div_le_div_of_nonneg_right (hwin _ hx.1 hx.2.1).2.1 hlam0.le)
    (fun k hk hk2 =>
      let h := hsz c hcs (k : ℝ) (by exact_mod_cast (by omega : 1 ≤ k)) (hkN k hk2)
      ⟨h.1, h.2.2.1⟩)
    (fun k hk => (hq (k : ℝ) (by exact_mod_cast hk)).2.2.2.2.1)
    (fun k hk => (hhts k hk).2.2.1)
    (fun k hk hk2 => by
      by_cases hkn : k ≤ P.n0
      · have h1 := hη2 k hk hkn
        have h2 : 1 ≤ (k : ℝ) ^ (2 / 3 : ℝ) :=
          Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ k)) (by norm_num)
        have h3 : 1 ≤ C1 * (k : ℝ) ^ (2 / 3 : ℝ) := by nlinarith only [hC1, h2]
        have h4 : lam c ≤ C1 * (k : ℝ) ^ (2 / 3 : ℝ) * lam c := by nlinarith only [h3, hlam0]
        linarith only [h1, h4]
      · exact hη1 k (by omega) hk2) k hk
  have hfac : ∀ s : Finset ℕ, ∑ m ∈ s,
      |((airyZero 1 - uSite P.toCutoffParams c (1 + 1 + m)) ^ 2 + epsU P c (1 + 1 + m) ^ 2) /
        (airyZero 1 - airyZero (1 + 1 + m)) ^ 2 - 1| ≤ Cp * Z * lam c := by
    intro s
    calc _ ≤ ∑ m ∈ s, Cp * lam c * ((1 + 1 + m : ℕ) : ℝ) ^ (-(4 / 3) : ℝ) :=
          Finset.sum_le_sum fun m _ => factor_close (k := 1 + 1 + m) (by omega) hlam0.le hlam1 hKd0 hKe0
            (hδ (1 + 1 + m) (by omega)) (hε (1 + 1 + m) (by omega))
      _ = Cp * lam c * ∑ m ∈ s, ((1 + 1 + m : ℕ) : ℝ) ^ (-(4 / 3) : ℝ) := by rw [Finset.mul_sum]
      _ ≤ Cp * lam c * Z := mul_le_mul_of_nonneg_left (hZ s) (mul_nonneg hCp0 hlam0.le)
      _ = Cp * Z * lam c := by ring
  have hmain := first_sample_close (wtip_tail_hyp P c) d (Cp * Z * lam c) hfac
  have hCZ : 0 ≤ Cp * Z := mul_nonneg hCp0 hZ0
  have hSle : Cp * Z * lam c ≤ 1 / 2 := by
    have h1 : Cp * Z * lam c ≤ Cp * Z * (1 / (2 * (Cp * Z + 1))) := mul_le_mul_of_nonneg_left hlam hCZ
    have h2 : Cp * Z * (1 / (2 * (Cp * Z + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith only [hCZ]
    exact h1.trans h2
  have hexp := exp_sub_one_le (mul_nonneg hCZ hlam0.le) hSle
  have ht : 0 ≤ c⁻¹ * Real.log c := mul_nonneg (inv_nonneg.mpr hc0.le) (Real.log_nonneg hc1)
  show |(Wtip P c d (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 + d| ≤ _
  have hM : 2 * Cp * Z ≤ max 1 (2 * Cp * Z) := le_max_right _ _
  have hM0 : 0 ≤ max 1 (2 * Cp * Z) := le_trans zero_le_one (le_max_left _ _)
  calc |(Wtip P c d (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 + d| ≤ |d| * (Real.exp (Cp * Z * lam c) - 1) := hmain
    _ ≤ |d| * (2 * (Cp * Z * lam c)) := mul_le_mul_of_nonneg_left hexp (abs_nonneg d)
    _ = (2 * Cp * Z) * (|d| * lam c) := by ring
    _ ≤ max 1 (2 * Cp * Z) * (|d| * lam c) := mul_le_mul_of_nonneg_right hM (mul_nonneg (abs_nonneg d) hlam0.le)
    _ ≤ max 1 (2 * Cp * Z) * (|d| * (lam c + c⁻¹ * Real.log c)) := by
        apply mul_le_mul_of_nonneg_left _ hM0
        exact mul_le_mul_of_nonneg_left (by linarith only [ht]) (abs_nonneg d)
    _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.e8vi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8vi

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
