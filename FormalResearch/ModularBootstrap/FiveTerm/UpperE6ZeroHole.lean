module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Cen
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6CenInt

/-!
# FIVE-U package E6, step F4: the zero comb inside the hole against its integral

Linear part of the assembly: with `g_lin(a) = log((σ(a - n + ς))²)`, `σ = s'(n)`, `ς = (s_n - x)/σ`,
the zero comb of the linear model over `|m| ≤ M` is `(2M+1) log σ² + log G_M(ς, 0)` (`lin_sum`) and its integral over
`[n - M - 1/2, n + M + 1/2]` is `(2M+1) log σ² + 2∫_{-(M+1/2)}^{M+1/2} log(t + ς) dt` (`int_glin`), so that
`lin_euler` gives `Z_lin - I_lin = log(4 sin²πς) + O(1/M)` (`lin_part`).  Class: proved.
-/

@[expose] public section

open Set MeasureTheory Finset

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open scoped Real Interval

/-- The linear model `g_lin(a) = log((σ (a - n + ς))²)`. -/
noncomputable def glin (σ n ς a : ℝ) : ℝ := Real.log ((σ * (a - n + ς)) ^ 2)

lemma sum_Icc_range (f : ℕ → ℝ) (M : ℕ) : ∑ m ∈ Icc 1 M, f m = ∑ k ∈ range M, f (k + 1) := by
  induction M with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

lemma glin_eq {σ n ς a : ℝ} (hσ : σ ≠ 0) (hτ : a - n + ς ≠ 0) :
    glin σ n ς a = Real.log (σ ^ 2) + Real.log ((a - n + ς) ^ 2) := by
  unfold glin
  rw [mul_pow, Real.log_mul (pow_ne_zero 2 hσ) (pow_ne_zero 2 hτ)]

/-- The zero comb of the linear model over `|m| ≤ M`. -/
lemma lin_sum {σ ς : ℝ} (hσ : σ ≠ 0) (hcos : Real.cos (2 * π * ς) ≠ 1) (n : ℝ) (M : ℕ) :
    glin σ n ς n + ∑ m ∈ Icc 1 M, (glin σ n ς (n + m) + glin σ n ς (n - m)) =
      (2 * M + 1) * Real.log (σ ^ 2) + Real.log (holeG M ς 0) := by
  have hne : ∀ m : ℤ, ς ≠ m := ne_int_of_cos hcos
  have h0 : ς ≠ 0 := by simpa using hne 0
  rw [log_holeG hcos M 0, sum_Icc_range]
  have e0 : glin σ n ς n = Real.log (σ ^ 2) + Real.log (ς ^ 2 + 0 ^ 2) := by
    rw [glin_eq hσ (by simpa using h0)]; simp
  have hterm : ∀ k ∈ range M, glin σ n ς (n + ((k + 1 : ℕ) : ℝ)) + glin σ n ς (n - ((k + 1 : ℕ) : ℝ)) =
      2 * Real.log (σ ^ 2) + (Real.log ((((k : ℝ) + 1) - ς) ^ 2 + 0 ^ 2) + Real.log ((((k : ℝ) + 1) + ς) ^ 2 + 0 ^ 2)) := by
    intro k _
    have h1 : ((k : ℝ) + 1) + ς ≠ 0 := by
      intro h; apply hne (-((k : ℤ) + 1)); push_cast; linarith
    have h2 : ((k : ℝ) + 1) - ς ≠ 0 := by
      intro h; apply hne ((k : ℤ) + 1); push_cast; linarith
    push_cast
    rw [glin_eq hσ (by rw [add_sub_cancel_left]; exact h1), glin_eq hσ (by
      rw [show n - ((k : ℝ) + 1) - n + ς = -(((k : ℝ) + 1) - ς) by ring]; exact neg_ne_zero.mpr h2)]
    rw [add_sub_cancel_left, show n - ((k : ℝ) + 1) - n + ς = -(((k : ℝ) + 1) - ς) by ring, neg_sq]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    ring
  rw [e0, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Integrability and the integral of the linear model over `[n - A, n + A]`. -/
lemma int_glin {σ : ℝ} (hσ : σ ≠ 0) (n ς A : ℝ) :
    IntervalIntegrable (glin σ n ς) volume (n - A) (n + A) ∧
      ∫ a in (n - A)..(n + A), glin σ n ς a =
        2 * A * Real.log (σ ^ 2) + 2 * ∫ t in (-A)..A, Real.log (t + ς) := by
  have hae : ∀ᵐ a ∂(volume : Measure ℝ), a ∈ Ι (n - A) (n + A) →
      glin σ n ς a = Real.log (σ ^ 2) + 2 * Real.log (a + (ς - n)) := by
    filter_upwards [(Set.toFinite ({n - ς} : Set ℝ)).countable.ae_notMem volume] with a ha _
    have hτ : a - n + ς ≠ 0 := fun h => ha (by simp; linarith)
    have hl : Real.log ((a - n + ς) ^ 2) = 2 * Real.log (a + (ς - n)) := by
      rw [Real.log_pow, show a - n + ς = a + (ς - n) by ring]; push_cast; ring
    rw [glin_eq hσ hτ, hl]
  have hint : IntervalIntegrable (fun a => Real.log (σ ^ 2) + 2 * Real.log (a + (ς - n))) volume (n - A) (n + A) :=
    intervalIntegrable_const.add ((intervalIntegrable_log_add (ς - n) _ _).const_mul 2)
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff] at hint ⊢
    exact hint.congr (by filter_upwards [(ae_restrict_iff' measurableSet_uIoc).mpr hae] with a ha using ha.symm)
  · rw [intervalIntegral.integral_congr_ae hae]
    rw [intervalIntegral.integral_add intervalIntegrable_const ((intervalIntegrable_log_add (ς - n) _ _).const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right (fun u => Real.log u) (ς - n),
      intervalIntegral.integral_comp_add_right (fun u => Real.log u) ς]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    have e1 : n - A + (ς - n) = -A + ς := by ring
    have e2 : n + A + (ς - n) = A + ς := by ring
    rw [e1, e2]
    ring

/-- **Linear part**: the zero comb of the linear model against its integral over the hole. -/
theorem lin_part {σ : ℝ} (hσ : 0 < σ) {ς : ℝ} (hς : |ς| ≤ 3 / 4) (hcos : Real.cos (2 * π * ς) ≠ 1) (n : ℝ) (M : ℕ)
    (hM : 3 ≤ M) :
    IntervalIntegrable (glin σ n ς) volume (n - ((M : ℝ) + 1 / 2)) (n + ((M : ℝ) + 1 / 2)) ∧
    |(glin σ n ς n + ∑ m ∈ Icc 1 M, (glin σ n ς (n + m) + glin σ n ς (n - m))) -
        (∫ a in (n - ((M : ℝ) + 1 / 2))..(n + ((M : ℝ) + 1 / 2)), glin σ n ς a) -
        Real.log (4 * Real.sin (π * ς) ^ 2)| ≤ 12 / M := by
  obtain ⟨hi, hI⟩ := int_glin hσ.ne' n ς ((M : ℝ) + 1 / 2)
  refine ⟨hi, ?_⟩
  rw [lin_sum hσ.ne' hcos n M, hI]
  have := lin_euler M hM ς hς hcos
  have e : (2 * (M : ℝ) + 1) * Real.log (σ ^ 2) + Real.log (holeG M ς 0) -
      (2 * ((M : ℝ) + 1 / 2) * Real.log (σ ^ 2) + 2 * ∫ t in (-((M : ℝ) + 1 / 2))..((M : ℝ) + 1 / 2), Real.log (t + ς)) -
      Real.log (4 * Real.sin (π * ς) ^ 2) =
      Real.log (holeG M ς 0) - 2 * (∫ t in (-((M : ℝ) + 1 / 2))..((M : ℝ) + 1 / 2), Real.log (t + ς)) -
        Real.log (4 * Real.sin (π * ς) ^ 2) := by ring
  rw [e]; exact this

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.lin_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lin_part


/-- On the outer region `3/2 ≤ |a - n| ≤ n/2`, `s a ≠ x`, `a - n + ς ≠ 0`, `a ≥ 1`. -/
lemma outer_ne {s s1 s2 s3 : ℝ → ℝ} {C0 n x a : ℝ} (hs : ScaleHyp s s1 s2 s3 C0) (hn : 3 * C0 + 2 ≤ n)
    (hx1 : s (n - 1 / 2) ≤ x) (hx2 : x ≤ s (n + 1 / 2)) (h1 : 3 / 2 ≤ |a - n|) (h2 : |a - n| ≤ n / 2) :
    1 ≤ a ∧ s a - x ≠ 0 ∧ a - n + (s n - x) / s1 n ≠ 0 := by
  have hn2 : 2 ≤ n := by linarith [hs.c0]
  have hσ : 0 < s1 n := hs.pos n (by linarith)
  have hς := hs.varsigma_le hn hx1 hx2
  have ha1 : 1 ≤ a := by have := abs_le.mp h2; linarith [this.1]
  have hat : 0 < |a - n| := by linarith
  have hq : 0 < Real.exp (-C0) / 2 := by positivity
  have hD := abs_D_ge hs hn2 hx1 hx2 (by linarith) h2
  have hDp : 0 < |s a - x| := lt_of_lt_of_le (by positivity) hD
  refine ⟨ha1, abs_pos.mp hDp, ?_⟩
  have hτ : |a - n| / 2 ≤ |a - n + (s n - x) / s1 n| := by
    have := abs_sub_abs_le_abs_sub (a - n) (-((s n - x) / s1 n))
    rw [abs_neg, sub_neg_eq_add] at this
    linarith
  have : 0 < |a - n + (s n - x) / s1 n| := lt_of_lt_of_le (by positivity) hτ
  exact abs_pos.mp this

lemma phi_cell_int {s s1 s2 s3 : ℝ → ℝ} {C0 n x k : ℝ} (hs : ScaleHyp s s1 s2 s3 C0) (hn : 3 * C0 + 2 ≤ n)
    (hx1 : s (n - 1 / 2) ≤ x) (hx2 : x ≤ s (n + 1 / 2)) (h1 : 2 ≤ |k - n|) (h2 : |k - n| + 1 / 2 ≤ n / 2) :
    IntervalIntegrable (phiF s x n (s1 n) ((s n - x) / s1 n)) volume (k - 1 / 2) (k + 1 / 2) := by
  have hσ : 0 < s1 n := hs.pos n (by linarith [hs.c0])
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by linarith)]
  intro a ha
  have hin : 3 / 2 ≤ |a - n| ∧ |a - n| ≤ n / 2 := by
    have h3 : |a - k| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [ha.1, ha.2]
    constructor
    · have := abs_sub_abs_le_abs_sub (k - n) (a - n)
      have h4 : |(k - n) - (a - n)| = |a - k| := by
        rw [show (k - n) - (a - n) = -(a - k) by ring, abs_neg]
      linarith
    · have := abs_add_le (k - n) (a - k)
      rw [show (k - n) + (a - k) = a - n by ring] at this
      linarith
  obtain ⟨ha1, hD, hτ⟩ := outer_ne hs hn hx1 hx2 hin.1 hin.2
  exact ((phiF_deriv hs ha1 hσ.ne' hD hτ).1.continuousAt).continuousWithinAt

/-- `φ = g - g_lin` with `σ = s'(n)`, `ς = (s_n - x)/σ`. -/
noncomputable abbrev phiN (s s1 : ℝ → ℝ) (x n : ℝ) : ℝ → ℝ := phiF s x n (s1 n) ((s n - x) / s1 n)

/-- **The sum of `φ` over the hole against its integral**: integrability on `[n - M - 1/2, n + M + 1/2]` and
`Σ_{|m|≤M} φ(n+m) - ∫ φ = (central cells) + Σ_{2≤m≤M} (cell remainders at n ± m)`. -/
theorem phi_range {C0 : ℝ} (hC0 : 0 ≤ C0) : ∀ (s s1 s2 s3 : ℝ → ℝ) (x n : ℝ), ScaleHyp s s1 s2 s3 C0 →
    3 * C0 + 2 ≤ n → 4 * C0 * Real.exp C0 ≤ n → 3 ≤ n → s (n - 1 / 2) ≤ x → x ≤ s (n + 1 / 2) →
    ∀ M : ℕ, 1 ≤ M → (M : ℝ) + 1 / 2 ≤ n / 2 →
      IntervalIntegrable (phiN s s1 x n) volume (n - ((M : ℝ) + 1 / 2)) (n + ((M : ℝ) + 1 / 2)) ∧
      (phiN s s1 x n n + ∑ m ∈ Icc 1 M, (phiN s s1 x n (n + m) + phiN s s1 x n (n - m))) -
          ∫ a in (n - ((M : ℝ) + 1 / 2))..(n + ((M : ℝ) + 1 / 2)), phiN s s1 x n a =
        (phiN s s1 x n (n - 1) + phiN s s1 x n n + phiN s s1 x n (n + 1) -
            ∫ a in (n - 3 / 2)..(n + 3 / 2), phiN s s1 x n a) +
          ∑ m ∈ Icc 2 M, (cellPhi s x n (s1 n) ((s n - x) / s1 n) (n + m) +
            cellPhi s x n (s1 n) ((s n - x) / s1 n) (n - m)) := by
  obtain ⟨K, hK, hcen⟩ := central_phi hC0
  intro s s1 s2 s3 x n hs hn1 hn2 hn hx1 hx2 M hM
  induction M, hM using Nat.le_induction with
  | base =>
    intro _
    obtain ⟨hint, _⟩ := hcen s s1 s2 s3 x n hs hn1 hn2 hn hx1 hx2
    have e1 : n - (((1 : ℕ) : ℝ) + 1 / 2) = n - 3 / 2 := by push_cast; ring
    have e2 : n + (((1 : ℕ) : ℝ) + 1 / 2) = n + 3 / 2 := by push_cast; ring
    rw [e1, e2]
    refine ⟨hint, ?_⟩
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Finset.Icc_eq_empty_of_lt (by norm_num : 1 < 2),
      Finset.sum_empty, add_zero]
    ring
  | succ k hk ih =>
    intro hkn
    have hkn' : (k : ℝ) + 1 / 2 ≤ n / 2 := by push_cast at hkn; linarith
    obtain ⟨hint, hsum⟩ := ih hkn'
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hσ : 0 < s1 n := hs.pos n (by linarith [hs.c0])
    have hcR : IntervalIntegrable (phiN s s1 x n) volume (n + ((k : ℝ) + 1) - 1 / 2) (n + ((k : ℝ) + 1) + 1 / 2) :=
      phi_cell_int hs hn1 hx1 hx2 (by rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]; linarith)
        (by rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]; push_cast at hkn; linarith)
    have hcL : IntervalIntegrable (phiN s s1 x n) volume (n - ((k : ℝ) + 1) - 1 / 2) (n - ((k : ℝ) + 1) + 1 / 2) :=
      phi_cell_int hs hn1 hx1 hx2 (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]; linarith)
        (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]; push_cast at hkn; linarith)
    have eL1 : n - (((k + 1 : ℕ) : ℝ) + 1 / 2) = n - ((k : ℝ) + 1) - 1 / 2 := by push_cast; ring
    have eR1 : n + (((k + 1 : ℕ) : ℝ) + 1 / 2) = n + ((k : ℝ) + 1) + 1 / 2 := by push_cast; ring
    have eL2 : n - ((k : ℝ) + 1) + 1 / 2 = n - ((k : ℝ) + 1 / 2) := by ring
    have eR2 : n + ((k : ℝ) + 1) - 1 / 2 = n + ((k : ℝ) + 1 / 2) := by ring
    rw [eL2] at hcL
    rw [eR2] at hcR
    rw [eL1, eR1]
    have hI : IntervalIntegrable (phiN s s1 x n) volume (n - ((k : ℝ) + 1) - 1 / 2) (n + ((k : ℝ) + 1) + 1 / 2) :=
      (hcL.trans hint).trans hcR
    refine ⟨hI, ?_⟩
    have hsplit : ∫ a in (n - ((k : ℝ) + 1) - 1 / 2)..(n + ((k : ℝ) + 1) + 1 / 2), phiN s s1 x n a =
        (∫ a in (n - ((k : ℝ) + 1) - 1 / 2)..(n - ((k : ℝ) + 1 / 2)), phiN s s1 x n a) +
        (∫ a in (n - ((k : ℝ) + 1 / 2))..(n + ((k : ℝ) + 1 / 2)), phiN s s1 x n a) +
        ∫ a in (n + ((k : ℝ) + 1 / 2))..(n + ((k : ℝ) + 1) + 1 / 2), phiN s s1 x n a := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals hcL hint
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hcL.trans hint) hcR
      linarith
    rw [hsplit]
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    have hcL' : cellPhi s x n (s1 n) ((s n - x) / s1 n) (n - ((k + 1 : ℕ) : ℝ)) =
        phiN s s1 x n (n - ((k + 1 : ℕ) : ℝ)) - ∫ a in (n - ((k : ℝ) + 1) - 1 / 2)..(n - ((k : ℝ) + 1 / 2)), phiN s s1 x n a := by
      unfold cellPhi phiN
      push_cast
      rw [show n - ((k : ℝ) + 1) - 1 / 2 = n - ((k : ℝ) + 1) - 1 / 2 by rfl, show n - ((k : ℝ) + 1) + 1 / 2 = n - ((k : ℝ) + 1 / 2) by ring]
    have hcR' : cellPhi s x n (s1 n) ((s n - x) / s1 n) (n + ((k + 1 : ℕ) : ℝ)) =
        phiN s s1 x n (n + ((k + 1 : ℕ) : ℝ)) - ∫ a in (n + ((k : ℝ) + 1 / 2))..(n + ((k : ℝ) + 1) + 1 / 2), phiN s s1 x n a := by
      unfold cellPhi phiN
      push_cast
      rw [show n + ((k : ℝ) + 1) - 1 / 2 = n + ((k : ℝ) + 1 / 2) by ring]
    rw [hcL', hcR']
    linarith [hsum]

/-- **F4: the zero comb inside the hole against its integral.**  For a site curve `s` (`ScaleHyp`), `x` in the cell `n`
(`ς = (s_n - x)/s'_n ∉ ℤ`) and `3 ≤ M`, `M + 1/2 ≤ n/2`, `n ≥ n₁(C₀)`:
`g = log((s - x)²)` is integrable on `[n - M - 1/2, n + M + 1/2]` and
`|Σ_{|m|≤M} g(n+m) - ∫ g - log(4 sin²(πς))| ≤ 12/M + K (1 + log n)/n`.
Together with `hole_sum_asymp` this gives `log(2(cosh 2π√W - cos 2πς))` for the hole `∏((s_k - x)² + w_k)`. -/
theorem zero_hole {C0 : ℝ} (hC0 : 0 ≤ C0) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (s s1 s2 s3 : ℝ → ℝ) (x : ℝ) (n M : ℕ), ScaleHyp s s1 s2 s3 C0 → 3 * C0 + 2 ≤ (n : ℝ) →
      4 * C0 * Real.exp C0 ≤ (n : ℝ) → 3 ≤ (n : ℝ) → s ((n : ℝ) - 1 / 2) ≤ x → x ≤ s ((n : ℝ) + 1 / 2) →
      Real.cos (2 * π * ((s n - x) / s1 n)) ≠ 1 → 3 ≤ M → (M : ℝ) + 1 / 2 ≤ n / 2 →
      IntervalIntegrable (fun a => Real.log ((s a - x) ^ 2)) volume
          ((n : ℝ) - ((M : ℝ) + 1 / 2)) ((n : ℝ) + ((M : ℝ) + 1 / 2)) ∧
      |(Real.log ((s n - x) ^ 2) + ∑ m ∈ Icc 1 M, (Real.log ((s ((n : ℝ) + m) - x) ^ 2) +
            Real.log ((s ((n : ℝ) - m) - x) ^ 2))) -
          (∫ a in ((n : ℝ) - ((M : ℝ) + 1 / 2))..((n : ℝ) + ((M : ℝ) + 1 / 2)), Real.log ((s a - x) ^ 2)) -
          Real.log (4 * Real.sin (π * ((s n - x) / s1 n)) ^ 2)| ≤
        12 / M + K * ((1 + Real.log n) / n) := by
  obtain ⟨Kc, hKc, hcen⟩ := central_phi hC0
  obtain ⟨Ko, hKo, hout⟩ := outer_sum hC0
  refine ⟨Kc + Ko, by positivity, ?_⟩
  intro s s1 s2 s3 x n M hs hn1 hn2 hn hx1 hx2 hcos hM hMn
  have hn0 : (0 : ℝ) < n := by linarith
  have hσ : 0 < s1 n := hs.pos n (by linarith)
  have hς := hs.varsigma_le hn1 hx1 hx2
  set σ := s1 n with hσdef
  set ς := (s n - x) / σ with hςdef
  have hM1 : 1 ≤ M := by omega
  obtain ⟨hφi, hφs⟩ := phi_range hC0 s s1 s2 s3 x n hs hn1 hn2 hn hx1 hx2 M hM1 hMn
  obtain ⟨hli, hlb⟩ := lin_part hσ hς hcos (n : ℝ) M hM
  have hgfun : (fun a => Real.log ((s a - x) ^ 2)) = fun a => glin σ n ς a + phiN s s1 x n a := by
    funext a; simp only [phiN, phiF, glin]; ring
  have hgi : IntervalIntegrable (fun a => Real.log ((s a - x) ^ 2)) volume
      ((n : ℝ) - ((M : ℝ) + 1 / 2)) ((n : ℝ) + ((M : ℝ) + 1 / 2)) := by
    rw [hgfun]; exact hli.add hφi
  refine ⟨hgi, ?_⟩
  have hIeq : ∫ a in ((n : ℝ) - ((M : ℝ) + 1 / 2))..((n : ℝ) + ((M : ℝ) + 1 / 2)), Real.log ((s a - x) ^ 2) =
      (∫ a in ((n : ℝ) - ((M : ℝ) + 1 / 2))..((n : ℝ) + ((M : ℝ) + 1 / 2)), glin σ n ς a) +
        ∫ a in ((n : ℝ) - ((M : ℝ) + 1 / 2))..((n : ℝ) + ((M : ℝ) + 1 / 2)), phiN s s1 x n a := by
    rw [hgfun]; exact intervalIntegral.integral_add hli hφi
  have hg0 : ∀ a, Real.log ((s a - x) ^ 2) = glin σ n ς a + phiN s s1 x n a := fun a => by
    simp only [phiN, phiF, glin]; ring
  have hZeq : (Real.log ((s n - x) ^ 2) + ∑ m ∈ Icc 1 M, (Real.log ((s ((n : ℝ) + m) - x) ^ 2) +
            Real.log ((s ((n : ℝ) - m) - x) ^ 2))) =
      (glin σ n ς n + ∑ m ∈ Icc 1 M, (glin σ n ς ((n : ℝ) + m) + glin σ n ς ((n : ℝ) - m))) +
      (phiN s s1 x n n + ∑ m ∈ Icc 1 M, (phiN s s1 x n ((n : ℝ) + m) + phiN s s1 x n ((n : ℝ) - m))) := by
    simp only [hg0]
    simp only [Finset.sum_add_distrib]
    ring
  rw [hIeq, hZeq]
  -- the `φ` part
  obtain ⟨hcen1, hcen2⟩ := hcen s s1 s2 s3 x n hs hn1 hn2 hn hx1 hx2
  have hou := hout s s1 s2 s3 x n M hs hn1 hx1 hx2 (by omega) hMn
  have hcen3 : |phiN s s1 x n ((n : ℝ) - 1) + phiN s s1 x n n + phiN s s1 x n ((n : ℝ) + 1) -
      ∫ a in ((n : ℝ) - 3 / 2)..((n : ℝ) + 3 / 2), phiN s s1 x n a| ≤ Kc * (1 / n) := by
    refine hcen2.trans (le_of_eq ?_); ring
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hq : 1 / (n : ℝ) ≤ (1 + Real.log n) / n := div_le_div_of_nonneg_right (by linarith) hn0.le
  have hq2 : 0 ≤ (1 + Real.log n) / (n : ℝ) := by positivity
  set Zφ := phiN s s1 x n n + ∑ m ∈ Icc 1 M, (phiN s s1 x n ((n : ℝ) + m) + phiN s s1 x n ((n : ℝ) - m)) with hZφ
  set Iφ := ∫ a in ((n : ℝ) - ((M : ℝ) + 1 / 2))..((n : ℝ) + ((M : ℝ) + 1 / 2)), phiN s s1 x n a with hIφ
  have hφb : |Zφ - Iφ| ≤ Kc * ((1 + Real.log n) / n) + Ko * ((1 + Real.log n) / n) := by
    rw [hφs]
    refine (abs_add_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left hq hKc
    linarith
  have hsplit : (glin σ n ς n + ∑ m ∈ Icc 1 M, (glin σ n ς ((n : ℝ) + m) + glin σ n ς ((n : ℝ) - m)) + Zφ) -
        ((∫ a in ((n : ℝ) - ((M : ℝ) + 1 / 2))..((n : ℝ) + ((M : ℝ) + 1 / 2)), glin σ n ς a) + Iφ) -
        Real.log (4 * Real.sin (π * ς) ^ 2) =
      ((glin σ n ς n + ∑ m ∈ Icc 1 M, (glin σ n ς ((n : ℝ) + m) + glin σ n ς ((n : ℝ) - m))) -
        (∫ a in ((n : ℝ) - ((M : ℝ) + 1 / 2))..((n : ℝ) + ((M : ℝ) + 1 / 2)), glin σ n ς a) -
        Real.log (4 * Real.sin (π * ς) ^ 2)) + (Zφ - Iφ) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have : (Kc + Ko) * ((1 + Real.log n) / n) = Kc * ((1 + Real.log n) / n) + Ko * ((1 + Real.log n) / n) := by ring
  rw [this]
  linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.zero_hole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_hole

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
