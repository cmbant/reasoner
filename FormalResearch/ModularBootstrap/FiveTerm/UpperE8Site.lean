module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Factor
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Shell

/-!
# FIVE-U package E8, part 6: uniform site data

`site_data`: in the `UniformEst` shell (so with a constant `C` depending only on `(r_*, ν_0, K_δ)`), for all `k ≥ 2`:
`|a_k - u_k| ≤ C λ k^{-2/3}` and `ε_{k,u}² ≤ C λ` (`site_shift_bound`, `eps_sq_bound` fed with `E1`, `tilde_derivs`,
`chiSh_sizes`).  The `E1` range is restricted to `ν_0 ≤ k_tip/10` (needed by `tilde_derivs`).  Consumers: `e8vi`, the envelope
`(i)` of `E8`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Window
  FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.Upper.Comb

/-- **`E8vi`: the first sample of the tapered Airy product** (`|W_D^tip(a_1; d)/Ai'(a_1)² + d| ≤ C |d| (λ + c'^{-1} log c')`). -/
theorem site_data3 : UniformEst fun _ C P c _ =>
    (∀ k : ℕ, 2 ≤ k → |airyZero k - uSite P.toCutoffParams c k| ≤ C * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) ∧
      (∀ k : ℕ, 2 ≤ k → epsU P c k ^ 2 ≤ C * lam c) ∧
      ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
        epsU P c k ^ 2 ≤ C * eta P c k ^ 2 * (k : ℝ) ^ (-(2 / 3) : ℝ) := by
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
  have hC10 : 0 ≤ C1 := by linarith
  have hB0 : 0 ≤ B := by linarith
  set Ke : ℝ := kappaComb ^ 2 * B ^ 2 * C1 ^ 2 * (25 / 4) * C1 with hKe
  have hKe0 : 0 ≤ Ke := by positivity
  set Ke2 : ℝ := kappaComb ^ 2 * B ^ 2 * C1 ^ 2 * (25 / 4) with hKe2
  have hKe20 : 0 ≤ Ke2 := by positivity
  refine ⟨max 1 (max Kd (max Ke Ke2)), le_max_left _ _, fun P hPP hR => ?_⟩
  subst hPP
  have hR1ok : R1.ok P := ⟨hok0, hR.2.1, hR.2.2⟩
  intro D hD
  obtain ⟨c0', hP1c⟩ := hP1 P rfl hR1ok D hD
  refine ⟨max c0' (max c1t (max c1s (max 1 (2 / P.ν0)))), fun c hc d hd => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hcc0, hct, hcs, hc1, hcν⟩ := hc
  have hc0 : 0 < c := by linarith
  have hν0 := P.ν0_pos
  have h2c : 2 ≤ P.ν0 * c := by
    have := (div_le_iff₀ hν0).mp hcν
    linarith only [this]
  have hlam0 := lam_pos' hc0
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
  have hM1 : Kd ≤ max 1 (max Kd (max Ke Ke2)) := (le_max_left _ _).trans (le_max_right _ _)
  have hM2 : kappaComb ^ 2 * B ^ 2 * C1 ^ 2 * (25 / 4) * C1 ≤ max 1 (max Kd (max Ke Ke2)) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hM3 : Ke2 ≤ max 1 (max Kd (max Ke Ke2)) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hη3 : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
      epsU P c k ^ 2 ≤ Ke2 * eta P c k ^ 2 * (k : ℝ) ^ (-(2 / 3) : ℝ) := fun k hk hk2 =>
    eps_eta_bound P hc0 (B := B) (C5 := C1)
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
    (fun k hk => (hhts k hk).2.2.1) k hk hk2
  refine ⟨fun k hk => (hδ k hk).trans ?_, fun k hk => (hε k hk).trans ?_, fun k hk hk2 => (hη3 k hk hk2).trans ?_⟩
  · have hp : 0 ≤ lam c * (k : ℝ) ^ (-(2 / 3) : ℝ) := mul_nonneg hlam0.le (Real.rpow_nonneg (by positivity) _)
    nlinarith only [mul_le_mul_of_nonneg_right hM1 hp]
  · nlinarith only [mul_le_mul_of_nonneg_right hM2 hlam0.le]
  · have hp : 0 ≤ eta P c k ^ 2 * (k : ℝ) ^ (-(2 / 3) : ℝ) :=
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
    nlinarith only [mul_le_mul_of_nonneg_right hM3 hp]

/-- The pair `(a_k - u_k, ε_{k,u}²)` is `O(λ)`-small (the first two clauses of `site_data3`). -/
theorem site_data : UniformEst fun _ C P c _ =>
    (∀ k : ℕ, 2 ≤ k → |airyZero k - uSite P.toCutoffParams c k| ≤ C * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) ∧
      ∀ k : ℕ, 2 ≤ k → epsU P c k ^ 2 ≤ C * lam c :=
  UpperDesign.UniformEst.imp site_data3 ⟨0, fun _ _ _ _ _ _ h => ⟨h.1, h.2.1⟩⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.site_data3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms site_data3

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.site_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms site_data

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
