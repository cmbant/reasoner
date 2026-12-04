module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TipLin
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TipSites
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TipFjet
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Taper

/-!
# FIVE-U package E6, step S2 (auxiliary facts for the tip sum rule)

* `chi1_close`: the first site satisfies `ξ_* < χ'_1(d) ≤ ξ_* + Q λ` for `|d| ≤ 1/100`;
* `lam_inv_le`: `c⁻¹ ≤ k_tip^{2/3} λ` for `c ≥ 1`; `lam_sq_le`: `λ² ≤ k_tip^{-4/3} c⁻¹`;
* `integral_cells`: `∫_{3/2}^{K+1/2} F = ∑_{k=2}^K ∫_{k-1/2}^{k+1/2} F` for `F` continuous on `[1, b]`.

Class: proved.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open UpperDesign UpperE1 UpperE2 OuterStrip FormalResearch.Special

lemma lam_eq_mul {c : ℝ} (hc : 0 < c) : lam c = kTip ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ) := by
  unfold lam lambdaComb
  exact Real.mul_rpow kTip_pos.le hc.le

lemma lam_inv_le {c : ℝ} (hc : 1 ≤ c) : c⁻¹ ≤ kTip ^ (2 / 3 : ℝ) * lam c := by
  have hc0 : 0 < c := by linarith
  have hk := kTip_pos
  rw [lam_eq_mul hc0, ← mul_assoc, ← Real.rpow_add hk, add_neg_cancel, Real.rpow_zero, one_mul,
    ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hc (by norm_num)

lemma lam_sq_le {c : ℝ} (hc : 1 ≤ c) : lam c ^ 2 ≤ kTip ^ (-(4 / 3) : ℝ) * c⁻¹ := by
  have hc0 : 0 < c := by linarith
  have h1 := lam_sq_mul_cbrt hc0
  have h2 : 1 ≤ c ^ (1 / 3 : ℝ) := Real.one_le_rpow hc (by norm_num)
  have h3 : 0 ≤ lam c ^ 2 := sq_nonneg _
  nlinarith only [h1, h2, h3]

/-- **The first site is within `O(λ)` of the tip.** -/
theorem chi1Of_close (D : OuterTipDatum) (P : CutoffParams) : ∃ Q c1 : ℝ, 0 ≤ Q ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 →
    xiStar < chi1Of D P c d ∧ chi1Of D P c d - xiStar ≤ Q * lam c := by
  obtain ⟨c1i, hc1i, hinv⟩ := tauHatInvOf_spec D P
  obtain ⟨Kw, c1w, hKw, hc1w, hlip⟩ := tauHatOf_lip_below D P
  obtain ⟨B, c1h, hB, hc1h, hchart⟩ := tauHatOf_tip_chart D P
  obtain ⟨c1l, hc1l, hlams⟩ := UpperE1.lam_le_of_large (ε := 1 / 2) (by norm_num)
  have hk := kTip_pos
  set kk : ℝ := kTip ^ (2 / 3 : ℝ) with hkk
  have hkk0 : 0 < kk := Real.rpow_pos_of_pos hk _
  refine ⟨2 + (Kw + 2 * B) * kk, max (max (max c1i c1w) (max c1h Kw)) (max 1 c1l), by positivity, (le_max_left 1 c1l).trans (le_max_right _ _),
    fun c hc d hd => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hci, hcw⟩, hch, hcK⟩, hc1, hcl⟩ := hc
  have hlam1 : lam c ≤ 1 / 2 := hlams c hcl
  have hc0 : 0 < c := by linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  obtain ⟨ha1, ha2⟩ := airyZero_one
  obtain ⟨hκ1, hκ2⟩ := kappaComb_bounds
  have habs : |airyZero 1| = -airyZero 1 := abs_of_neg (by linarith)
  have hd2 := abs_le.mp hd
  have hlev1 : 3 / 4 ≤ (|airyZero 1| + d) / kappaComb := by
    rw [le_div_iff₀ kappaComb_pos, habs]; nlinarith
  have hlev2 : (|airyZero 1| + d) / kappaComb ≤ 1 := by
    rw [div_le_iff₀ kappaComb_pos, habs]; nlinarith
  have hs1 : 3 / 4 * lam c ≤ lam c * (|airyZero 1| + d) / kappaComb := by
    rw [mul_div_assoc]; nlinarith
  have hs2 : lam c * (|airyZero 1| + d) / kappaComb ≤ 1 / 2 := by
    rw [mul_div_assoc]; nlinarith
  obtain ⟨hlo, hhi, hτs⟩ := hinv c hci _ hs1 hs2
  have hC1 := c1K0_pos
  set s := tauHatInvOf D P c (lam c * (|airyZero 1| + d) / kappaComb) with hsdef
  have hs : chi1Of D P c d = s := rfl
  rw [hs]
  have hlo' : xiStar < s := by
    have : 0 < lam c / (4 * (1 + c1K0)) := by positivity
    linarith
  refine ⟨hlo', ?_⟩
  have hinvc := lam_inv_le hc1
  have hτsle : tauHatOf D P c s ≤ lam c := by
    rw [hτs, mul_div_assoc]; nlinarith
  by_cases h : s ≤ xiStar + Kw / c
  · have : Kw / c ≤ Kw * kk * lam c := by
      rw [div_eq_mul_inv]; nlinarith only [hinvc, hKw]
    nlinarith only [h, this, hlam0, mul_pos (mul_pos hB hkk0) hlam0]
  · replace h := not_le.1 h
    have hx0 : xiStar < xiStar + Kw / c := by have : 0 < Kw / c := by positivity
                                              linarith
    have hx0le : xiStar + Kw / c ≤ xiStar + 1 := by
      have : Kw / c ≤ 1 := by rw [div_le_one hc0]; exact hcK
      linarith
    have hl := hlip c hcw (xiStar + Kw / c) s le_rfl h.le hhi
    obtain ⟨T1, T2, hch'⟩ := hchart c hch
    have hb := (abs_le.1 (hch' _ hx0 hx0le).2.2.2.2).1
    have hτlow := langerTau_ge_lin (le_of_lt hx0)
    have e1 : xiStar + Kw / c - xiStar = Kw / c := by ring
    rw [e1] at hτlow
    have hKc : 0 ≤ Kw / c := by positivity
    have hBc : B * c⁻¹ ≤ B * kk * lam c := by nlinarith only [hinvc, hB]
    have hKc' : Kw / c ≤ Kw * kk * lam c := by
      rw [div_eq_mul_inv]; nlinarith only [hinvc, hKw]
    nlinarith only [hl, hb, hτlow, hτsle, hKc, hBc, hKc', hlam0, mul_pos (mul_pos hB hkk0) hlam0]

/-- **The first site is within `O(λ)` of the tip** (Virasoro specialisation). -/
theorem chi1_close (P : CutoffParams) : ∃ Q c1 : ℝ, 0 ≤ Q ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 →
    xiStar < chi1 P c d ∧ chi1 P c d - xiStar ≤ Q * lam c := by
  obtain ⟨Q, c1, hQ, hc1, h⟩ := chi1Of_close virasoroOuterTipDatum P
  refine ⟨Q, c1, hQ, hc1, fun c hc d hd => ?_⟩
  simpa only [chi1Of_virasoro] using h c hc d hd

/-- `∫_{3/2}^{n+1/2} F = ∑_{k=2}^n ∫_{k-1/2}^{k+1/2} F` for `F` continuous on `[1, b]`, `n + 1/2 ≤ b`. -/
lemma integral_cells {F : ℝ → ℝ} {b : ℝ} (hF : ContinuousOn F (Icc 1 b)) :
    ∀ n : ℕ, 1 ≤ n → (n : ℝ) + 1 / 2 ≤ b →
      ∫ a in (3 / 2 : ℝ)..((n : ℝ) + 1 / 2), F a =
        ∑ k ∈ Finset.Icc 2 n, ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), F t := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro _; norm_num
  | succ m hm ih =>
    intro hb
    have hb' : (m : ℝ) + 1 / 2 ≤ b := by push_cast at hb; linarith
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [Finset.sum_Icc_succ_top (by omega), ← ih hb']
    have e1 : (((m + 1 : ℕ) : ℝ) - 1 / 2) = (m : ℝ) + 1 / 2 := by push_cast; ring
    have hmem : ∀ z : ℝ, 1 ≤ z → z ≤ b → z ∈ Icc 1 b := fun z h1 h2 => ⟨h1, h2⟩
    have h1 : IntervalIntegrable F volume (3 / 2) ((m : ℝ) + 1 / 2) :=
      (hF.mono (uIcc_subset_Icc (hmem _ (by norm_num) (by linarith)) (hmem _ (by linarith) hb'))).intervalIntegrable
    have h2 : IntervalIntegrable F volume ((m : ℝ) + 1 / 2) (((m + 1 : ℕ) : ℝ) + 1 / 2) :=
      (hF.mono (uIcc_subset_Icc (hmem _ (by linarith) hb') (hmem _ (by push_cast; linarith) hb))).intervalIntegrable
    rw [e1, intervalIntegral.integral_add_adjacent_intervals h1 h2]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.chi1_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chi1_close

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.integral_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_cells

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
