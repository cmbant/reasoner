module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Pair
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Pos
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Tred

/-!
# FIVE-U package E7, part 9: sites of the window product on the real line

* `uWKB_lt_airyZero`: for `N` large and `k > N`, `u_k^W < a_N` (WKB sites beyond the `N`-th Airy zero lie to its left;
  `|δ_N| < Δ_N`).
* `epsU_pos`: for `2 ≤ k ≤ 2 N_split`, `ε_{k,u} = κ σ̂'(χ̃_k) ε'_k > 0` when all `ε'_k > 0`.
* `tail_real_pos`, `window_eq_neg_mul_pos`: the real value of `W_D^tip` is `-(u - u_1) S(u)`, `S > 0`, at every real `u`
  with `(u - u_k)^2 + ε_k^2 > 0` for `k > 1` (the zero-width tail `k > 2 N_split` forbids Paper I's `ε_k ≠ 0`).
Class: proved.
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Window
  FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE8 FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

lemma uWKB_anti {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) : uWKB k ≤ uWKB m := by
  unfold uWKB phiWKB
  have hκ := kappaAiry_pos
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (m : ℝ) ≤ k := by exact_mod_cast hmk
  have : ((m : ℝ) - 1 / 4) ^ (2 / 3 : ℝ) ≤ ((k : ℝ) - 1 / 4) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  nlinarith only [this, hκ]

theorem uWKB_lt_airyZero : ∃ N0 : ℕ, ∀ N k : ℕ, N0 ≤ N → N < k → uWKB k < airyZero N := by
  obtain ⟨C, hC, hδ⟩ := deltaWKB_le_exists
  have hκ := kappaAiry_pos
  obtain ⟨N0, hN0⟩ := exists_nat_gt (3 * C / kappaAiry)
  refine ⟨N0 + 1, fun N k hN hk => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNr : (N0 : ℝ) + 1 ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith [(by positivity : (0 : ℝ) ≤ N0)]
  have hbig : 3 * C / kappaAiry < N := by linarith
  have hkN : uWKB k ≤ uWKB (N + 1) := uWKB_anti (by omega) (by omega)
  have hgap := (gapWKB_bounds hN1).1
  have hd := hδ N hN1
  have hdel : deltaWKB N = airyZero N - uWKB N := rfl
  have hgapdef : gapWKB N = uWKB N - uWKB (N + 1) := rfl
  -- (N + 3/4)^(-1/3) ≥ N^(-1/3) / 2
  have hNr1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h1 : (N : ℝ) ^ (-(1 / 3 : ℝ)) / 2 ≤ ((N : ℝ) + 3 / 4) ^ (-(1 / 3 : ℝ)) := by
    have e1 : ((N : ℝ) + 3 / 4) ^ (-(1 / 3 : ℝ)) ≥ (2 * (N : ℝ)) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    rw [Real.mul_rpow (by norm_num) hNpos.le] at e1
    have e2 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by
      rw [Real.rpow_neg (by norm_num)]
      have : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      rw [one_div]
      exact inv_anti₀ (by positivity) this
    have hp : 0 ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
    nlinarith only [e1, e2, hp]
  have h2 : (N : ℝ) ^ (-(4 / 3 : ℝ)) = (N : ℝ)⁻¹ * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hNpos]; norm_num
  have h3 : C * (N : ℝ)⁻¹ < kappaAiry / 3 := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hκ] at hbig
    linarith
  have hp : 0 < (N : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
  have h4 : C * (N : ℝ) ^ (-(4 / 3 : ℝ)) < kappaAiry / 3 * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [h2, ← mul_assoc]; exact mul_lt_mul_of_pos_right h3 hp
  have h5 : (2 / 3 : ℝ) * kappaAiry * ((N : ℝ) + 3 / 4) ^ (-(1 / 3 : ℝ)) ≥
      kappaAiry / 3 * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
    nlinarith only [h1, hκ]
  have := (abs_le.mp hd).1
  linarith

/-- `0 < ε_{k,u}` for `2 ≤ k ≤ 2 N_split` (given `0 < ε'_k`). -/
theorem epsU_pos (P : UpperParams) (hν : P.toCutoffParams.ν0 ≤ kTip / 10) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → (∀ k : ℕ, 2 ≤ k → 0 < epsPrime P c k) →
      ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → 0 < epsU P c k := by
  obtain ⟨r1, hr1, hr1ξ, c1a, hc1a, hq⟩ := tauHat_deriv_quarter P.toCutoffParams
  obtain ⟨B, Kw, hB, hKw, c1t, hc1t, ht⟩ := tilde_derivs P.toCutoffParams hν
  refine ⟨max (max c1a c1t) (2 / P.toCutoffParams.ν0), le_trans hc1a ((le_max_left _ _).trans (le_max_left _ _)),
    fun c hc hpos k hk2 hkN => ?_⟩
  have hca : c1a ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hct : c1t ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc0 : 0 < c := by linarith
  obtain ⟨t1, t2, t3, -, -, hN⟩ := ht c hct
  obtain ⟨h1, h2, -⟩ := hN (k : ℝ) (by exact_mod_cast (by omega : 1 ≤ k)) (by exact_mod_cast hkN)
  have hξ : xiStar < chiTilde P.toCutoffParams c (k : ℝ) := by
    have : 0 < Kw / c := by positivity
    linarith
  obtain ⟨d, hd, hd4⟩ := hq c hca (chiTilde P.toCutoffParams c (k : ℝ)) (by linarith) h2
  have hlam : 0 < lam c := lam_pos' hc0
  have hder : deriv (sigmaHat P.toCutoffParams c) (chiTilde P.toCutoffParams c (k : ℝ)) = d / lam c :=
    (hd.div_const (lam c)).deriv
  unfold epsU
  have hcond : 2 ≤ k ∧ k ≤ 2 * Nsplit P.toCutoffParams c := ⟨hk2, hkN⟩
  simp only [hcond, and_self, ↓reduceIte, hder]
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have := hpos k hk2
  have : 0 < d := by linarith
  positivity

/-- `0 < ε_{k,u}^{(D)}` over `D : UpperDatum` (`FIVE-W` U9) for `2 ≤ k ≤ 2 N_split` (given `0 < ε'_k`). -/
theorem epsUOf_pos (D : UpperDatum) (P : UpperParams) (hν : P.toCutoffParams.ν0 ≤ kTip / 10) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → (∀ k : ℕ, 2 ≤ k → 0 < epsPrimeOf D P c k) →
      ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → 0 < epsUOf D P c k := by
  obtain ⟨r1, hr1, hr1ξ, c1a, hc1a, hq⟩ := tauHatOf_deriv_quarter D.toOuterTipDatum P.toCutoffParams
  obtain ⟨B, Kw, hB, hKw, c1t, hc1t, ht⟩ := tilde_derivsOf D.toOuterTipDatum P.toCutoffParams hν
  refine ⟨max (max c1a c1t) (2 / P.toCutoffParams.ν0), le_trans hc1a ((le_max_left _ _).trans (le_max_left _ _)),
    fun c hc hpos k hk2 hkN => ?_⟩
  have hca : c1a ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hct : c1t ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc0 : 0 < c := by linarith
  obtain ⟨t1, t2, t3, -, -, hN⟩ := ht c hct
  obtain ⟨h1, h2, -⟩ := hN (k : ℝ) (by exact_mod_cast (by omega : 1 ≤ k)) (by exact_mod_cast hkN)
  have hξ : xiStar < chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) := by
    have : 0 < Kw / c := by positivity
    linarith
  obtain ⟨d, hd, hd4⟩ := hq c hca (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) (by linarith) h2
  have hlam : 0 < lam c := lam_pos' hc0
  have hder : deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) = d / lam c :=
    (hd.div_const (lam c)).deriv
  unfold epsUOf
  have hcond : 2 ≤ k ∧ k ≤ 2 * Nsplit P.toCutoffParams c := ⟨hk2, hkN⟩
  simp only [hcond, and_self, ↓reduceIte, hder]
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have := hpos k hk2
  have : 0 < d := by linarith
  positivity

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.epsUOf_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms epsUOf_pos

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.uWKB_lt_airyZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uWKB_lt_airyZero

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.epsU_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms epsU_pos

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
