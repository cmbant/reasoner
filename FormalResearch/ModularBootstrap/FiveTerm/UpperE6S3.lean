module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Low
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Scale

/-!
# FIVE-U package E6, S3 for the taper `χ̃`: all midpoint remainders outside the hole

`s3_chiTilde` combines `mid_near` (cells `j < |k - n| ≤ L`, `L = (n-1)/2`) with `s3_far` (cells `k > n + L` and
`k_0 ≤ k < n - L`) for `s = χ̃` using `chiTilde_scaleHyp`, `tailHyp_chiTilde`, `lowerHyp_chiTilde`.  With `σ = χ̃'(n)`:

* `|∑_{m=j+1}^{L} (R_{n+m} + R_{n-m})| ≤ K (1/j + (1 + log n)/n + n σ² + σ)`;
* the cells `k > n + L` form a summable series with `|∑ R_k| ≤ K/n`;
* for every `k_0 ≥ 2`, `|∑_{k=k_0}^{n-L-1} R_k| ≤ K/(k_0 - 1)` (take `k_0 = K_1 + 1`, `K_1 = ⌊N_split/2⌋`, so the
  error is `O(1/c)`).

Here `R_k = cellR x χ̃ k` is the midpoint remainder of `log (χ̃_a - x)²`-type comb summand `f_x ∘ χ̃`.  Class: proved.
-/

@[expose] public section

open Set Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open UpperDesign

theorem s3_chiTildeOf (D : OuterStrip.OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ K amin c1 : ℝ, 0 ≤ K ∧ 1 ≤ amin ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar < x → ∀ n : ℕ, 6 ≤ n → 2 * amin ≤ n →
      UpperE1.chiTildeOf D P c ((n : ℝ) - 1 / 2) ≤ x → x ≤ UpperE1.chiTildeOf D P c ((n : ℝ) + 1 / 2) →
      (∀ j : ℕ, 1 ≤ j → j ≤ (n - 1) / 2 →
        |∑ m ∈ Finset.Icc (j + 1) ((n - 1) / 2),
            (cellR x (UpperE1.chiTildeOf D P c) ((n : ℝ) + m) + cellR x (UpperE1.chiTildeOf D P c) ((n : ℝ) - m))| ≤
          K * (1 / (j : ℝ) + (1 + Real.log n) / n + n * deriv (UpperE1.chiTildeOf D P c) n ^ 2 + deriv (UpperE1.chiTildeOf D P c) n)) ∧
      (Summable (fun m : ℕ => cellR x (UpperE1.chiTildeOf D P c) (((n + (n - 1) / 2 + 1 : ℕ) : ℝ) + m)) ∧
        |∑' m : ℕ, cellR x (UpperE1.chiTildeOf D P c) (((n + (n - 1) / 2 + 1 : ℕ) : ℝ) + m)| ≤ K / n) ∧
      ∀ k0 : ℕ, 2 ≤ k0 →
        |∑ k ∈ Finset.Icc k0 (n - (n - 1) / 2 - 1), cellR x (UpperE1.chiTildeOf D P c) (k : ℝ)| ≤ K / ((k0 : ℝ) - 1) := by
  obtain ⟨C0, c1s, hc1s, hs⟩ := chiTildeOf_scaleHyp D P hν
  obtain ⟨B, c1t, hB, hc1t, ht⟩ := tailHyp_chiTildeOf D P hν
  obtain ⟨b, amin, c1l, hb, ha, hc1l, hl⟩ := lowerHyp_chiTildeOf D P hν
  have hC0 : 0 ≤ C0 := (hs c1s le_rfl).c0
  obtain ⟨Km, hKm, hmid⟩ := mid_near hC0
  obtain ⟨Cr, Cl, hCr, hCl, hfar⟩ := s3_far
  set KR : ℝ := ((2 * Cr / (1 - 1 / (5 / 4 : ℝ) ^ b) ^ 2) * B ^ 2 + (2 / (1 - 1 / (5 / 4 : ℝ) ^ b)) * C0 * B) with hKR
  set KL : ℝ := ((2 * Cl / (1 - (3 / 4 : ℝ) ^ b) ^ 2) * B ^ 2 + (2 / (1 - (3 / 4 : ℝ) ^ b)) * C0 * B) with hKL
  refine ⟨Km + |KR| + |KL|, amin, max (max c1s c1t) c1l, by positivity, ha,
    le_trans hc1s (le_trans (le_max_left _ _) (le_max_left _ _)), fun c hc x hx n hn hna hx1 hx2 => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcs, hct⟩, hcl⟩ := hc
  have hsc := hs c hcs
  have htc := ht c hct
  have hlc := hl c hcl
  have hxi := xiStar_pos
  have hn0 : (0 : ℝ) < n := by
    have : (6 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨⟨hr, hr2⟩, hl'⟩ := hfar hsc htc hlc hb ha hx n hn hna hx1 hx2
  refine ⟨fun j hj hjL => ?_, ⟨hr, ?_⟩, fun k0 hk0 => ?_⟩
  · have hLr : (((n - 1) / 2 : ℕ) : ℝ) + 1 / 2 ≤ n / 2 := by
      have : 2 * ((n - 1) / 2) + 1 ≤ n := by omega
      have h2 : 2 * (((n - 1) / 2 : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast this
      linarith
    have h := hmid (UpperE1.chiTildeOf D P c) _ _ _ hsc (fun a ha1 => (xiStar_pos.le.trans ((htc.gt a ha1).le)))
      x hx.le n j ((n - 1) / 2) (by exact_mod_cast (by omega : 2 ≤ n)) hj hjL hLr hx1 hx2
    have hσ : 0 ≤ deriv (UpperE1.chiTildeOf D P c) n := (hsc.pos n (by linarith)).le
    refine h.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · linarith [abs_nonneg KR, abs_nonneg KL]
    · have : 0 ≤ 1 / (j : ℝ) := by positivity
      have : 0 ≤ (1 + Real.log n) / n := by
        have h6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
        have : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
        positivity
      positivity
  · refine hr2.trans ?_
    have hL0 : (0 : ℝ) ≤ (((n - 1) / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have e : ((n + (n - 1) / 2 + 1 : ℕ) : ℝ) - 1 = n + (((n - 1) / 2 : ℕ) : ℝ) := by push_cast; ring
    rw [e]
    calc KR / (6 * (n + (((n - 1) / 2 : ℕ) : ℝ))) ≤ |KR| / (6 * (n + (((n - 1) / 2 : ℕ) : ℝ))) :=
          div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |KR| / n := div_le_div_of_nonneg_left (abs_nonneg _) hn0 (by linarith)
      _ ≤ (Km + |KR| + |KL|) / n := div_le_div_of_nonneg_right (by linarith [abs_nonneg KL]) hn0.le
  · refine (hl' k0 hk0).trans ?_
    have hk1 : (0 : ℝ) < (k0 : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k0 := by exact_mod_cast hk0
      linarith
    calc KL / (6 * ((k0 : ℝ) - 1)) ≤ |KL| / (6 * ((k0 : ℝ) - 1)) :=
          div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |KL| / ((k0 : ℝ) - 1) := div_le_div_of_nonneg_left (abs_nonneg _) hk1 (by linarith)
      _ ≤ (Km + |KR| + |KL|) / ((k0 : ℝ) - 1) :=
          div_le_div_of_nonneg_right (by linarith [abs_nonneg KR]) hk1.le

theorem s3_chiTilde (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ K amin c1 : ℝ, 0 ≤ K ∧ 1 ≤ amin ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar < x → ∀ n : ℕ, 6 ≤ n → 2 * amin ≤ n →
      chiTilde P c ((n : ℝ) - 1 / 2) ≤ x → x ≤ chiTilde P c ((n : ℝ) + 1 / 2) →
      (∀ j : ℕ, 1 ≤ j → j ≤ (n - 1) / 2 →
        |∑ m ∈ Finset.Icc (j + 1) ((n - 1) / 2),
            (cellR x (chiTilde P c) ((n : ℝ) + m) + cellR x (chiTilde P c) ((n : ℝ) - m))| ≤
          K * (1 / (j : ℝ) + (1 + Real.log n) / n + n * deriv (chiTilde P c) n ^ 2 + deriv (chiTilde P c) n)) ∧
      (Summable (fun m : ℕ => cellR x (chiTilde P c) (((n + (n - 1) / 2 + 1 : ℕ) : ℝ) + m)) ∧
        |∑' m : ℕ, cellR x (chiTilde P c) (((n + (n - 1) / 2 + 1 : ℕ) : ℝ) + m)| ≤ K / n) ∧
      ∀ k0 : ℕ, 2 ≤ k0 →
        |∑ k ∈ Finset.Icc k0 (n - (n - 1) / 2 - 1), cellR x (chiTilde P c) (k : ℝ)| ≤ K / ((k0 : ℝ) - 1) := by
  obtain ⟨K, amin, c1, hK, ha, hc1, h⟩ := s3_chiTildeOf OuterStrip.virasoroOuterTipDatum P hν
  refine ⟨K, amin, c1, hK, ha, hc1, fun c hc x hx n hn hna hx1 hx2 => ?_⟩
  have hfun := chiTildeOf_virasoro_fun P (show 0 < c by linarith)
  simpa only [hfun] using h c hc x hx n hn hna (by simpa only [hfun] using hx1) (by simpa only [hfun] using hx2)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.s3_chiTilde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms s3_chiTilde

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
