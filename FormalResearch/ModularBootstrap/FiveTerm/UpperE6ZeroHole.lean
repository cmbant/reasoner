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


end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
