module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6ZeroHole
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6HHole
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Hole

/-!
# FIVE-U package E6, S3/S4 glue: the whole hole of the comb against its integral

With `F(t) = realLogT x (s t)` (`= log|x - s t| + hfun x (s t)`), `ς = (s_n - x)/s'_n`, `W = w_n/s'_n²`:
`zero_hole` (`g = log((s-x)²) = 2 log|x - s|`), `h_hole` (the smooth part `hfun`) and `hole_sum_asymp`
(the Euler pair product) combine, using `4 sin²(πς) = 2(1 - cos 2πς)`, to

`2 [F(n) + ∑_{m=1}^M (F(n+m) + F(n-m))] - 2 ∫_{n-M-1/2}^{n+M+1/2} F + P = log 2 + log(cosh 2π√W - cos 2πς) + O(…)`,

`P` the pair sum `∑_{m}[log(1 + w(1+θ)/(s-x)²)] + log(1 + w_n/(s_n-x)²)` of the weights.  The only node coincidence
excluded is `s_n = x` (`cos 2πς ≠ 1`); the nodes `n ± m`, `m ≥ 1`, lie outside the cell of `x`, so `s ≠ x` there by
strict monotonicity.  Excluded points (`s_n = x`) are recovered at the assembly by continuity of both sides in `x`.
Class: proved.
-/

@[expose] public section

open Set MeasureTheory Finset
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb

lemma log_sq_eq (x y : ℝ) : Real.log ((y - x) ^ 2) = 2 * Real.log |x - y| := by
  rw [Real.log_pow, ← Real.log_abs (y - x), abs_sub_comm]
  norm_num

lemma log_four_sin_sq {ς a : ℝ} (h : Real.cos (2 * π * ς) ≠ 1) :
    Real.log (4 * Real.sin (π * ς) ^ 2) + Real.log ((Real.cosh a - Real.cos (2 * π * ς)) /
      (1 - Real.cos (2 * π * ς))) = Real.log 2 + Real.log (Real.cosh a - Real.cos (2 * π * ς)) := by
  have hc1 : Real.cos (2 * π * ς) < 1 := lt_of_le_of_ne (Real.cos_le_one _) h
  have hch := Real.one_le_cosh a
  have h4 : 4 * Real.sin (π * ς) ^ 2 = 2 * (1 - Real.cos (2 * π * ς)) := by
    have := Real.cos_sq_add_sin_sq (π * ς)
    have h2 : Real.cos (2 * π * ς) = 2 * Real.cos (π * ς) ^ 2 - 1 := by
      rw [show 2 * π * ς = 2 * (π * ς) by ring, Real.cos_two_mul]
    nlinarith only [this, h2]
  have hp : 0 < 1 - Real.cos (2 * π * ς) := by linarith
  have hD : 0 < Real.cosh a - Real.cos (2 * π * ς) := by linarith
  rw [h4, Real.log_mul (by norm_num) hp.ne', Real.log_div hD.ne' hp.ne']
  ring


lemma node_ne {s s1 s2 s3 : ℝ → ℝ} {C0 x : ℝ} (hs : ScaleHyp s s1 s2 s3 C0) {n M m : ℕ} (hn : 3 ≤ (n : ℝ))
    (hM : (M : ℝ) + 1 / 2 ≤ n / 2) (hx1 : s ((n : ℝ) - 1 / 2) ≤ x) (hx2 : x ≤ s ((n : ℝ) + 1 / 2))
    (hm1 : 1 ≤ m) (hmM : m ≤ M) : s ((n : ℝ) + m) ≠ x ∧ s ((n : ℝ) - m) ≠ x := by
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmM' : (m : ℝ) ≤ M := by exact_mod_cast hmM
  have hmono := s_strictMono hs
  constructor
  · have : s ((n : ℝ) + 1 / 2) < s ((n : ℝ) + m) :=
      hmono (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) (by linarith)
    exact ne_of_gt (lt_of_le_of_lt hx2 this)
  · have : s ((n : ℝ) - m) < s ((n : ℝ) - 1 / 2) :=
      hmono (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) (by linarith)
    exact ne_of_lt (lt_of_lt_of_le this hx1)

/-- **The hole of the comb against its integral** (Lemma C12 (1), hole step; see the module docstring).
`F t = realLogT x (s t)`; the left side is `2(F_n + ∑_{m=1}^M (F_{n+m} + F_{n-m})) - 2∫F` plus the weight pair sum
of `hole_sum_asymp`, the right side `log 2 + log(cosh 2π√W - cos 2πς)`. -/
theorem hole_glue {C0 c0 : ℝ} (hC0 : 0 ≤ C0) (hc0 : 1 ≤ c0) :
    ∃ K C n1 : ℝ, 0 ≤ K ∧ 0 ≤ C ∧
    ∀ (s s1 s2 s3 w w1 w2 θ : ℝ → ℝ), ScaleHyp s s1 s2 s3 C0 → WeightHyp w w1 w2 C0 →
      (∀ a, 1 ≤ a → 0 < s a) → ∀ (n M : ℕ) (x Wb : ℝ), xiStar ≤ x → n1 ≤ (n : ℝ) → 3 ≤ M →
        (M : ℝ) + 1 / 2 ≤ n / 2 → s ((n : ℝ) - 1 / 2) ≤ x → x ≤ s ((n : ℝ) + 1 / 2) →
        w n / (s1 n) ^ 2 ≤ Wb → Wb ≤ c0 →
        (∀ m ∈ Finset.Icc 1 M, 0 ≤ 1 + θ ((n : ℝ) + m) ∧ 0 ≤ 1 + θ ((n : ℝ) - m)) →
        Real.cos (2 * π * ((s n - x) / s1 n)) ≠ 1 →
        (((s n - x) / s1 n) ^ 2 + w n / s1 n ^ 2) / M ≤ 1 / 4 →
        IntervalIntegrable (fun t => realLogT x (s t)) volume ((n : ℝ) - M - 1 / 2) ((n : ℝ) + M + 1 / 2) ∧
        |2 * (realLogT x (s n) + ∑ m ∈ Finset.Icc 1 M, (realLogT x (s ((n : ℝ) + m)) + realLogT x (s ((n : ℝ) - m)))) -
          2 * (∫ t in ((n : ℝ) - M - 1 / 2)..((n : ℝ) + M + 1 / 2), realLogT x (s t)) +
          (∑ m ∈ Finset.Icc 1 M,
            (Real.log (1 + w ((n : ℝ) + m) * (1 + θ ((n : ℝ) + m)) / (s ((n : ℝ) + m) - x) ^ 2) +
              Real.log (1 + w ((n : ℝ) - m) * (1 + θ ((n : ℝ) - m)) / (s ((n : ℝ) - m) - x) ^ 2)) +
            Real.log (1 + (w n / s1 n ^ 2) / ((s n - x) / s1 n) ^ 2)) -
          (Real.log 2 + Real.log (Real.cosh (2 * π * Real.sqrt (w n / s1 n ^ 2)) -
            Real.cos (2 * π * ((s n - x) / s1 n))))| ≤
          12 / M + K * ((1 + Real.log n) / n) + K * (M * s1 n ^ 2 + M * s1 n / n + s1 n) +
          C * Wb / n + C * ∑ m ∈ Finset.Icc 1 M,
            (w ((n : ℝ) + m) * |θ ((n : ℝ) + m)| + w ((n : ℝ) - m) * |θ ((n : ℝ) - m)|) /
              (s1 n ^ 2 * (m : ℝ) ^ 2) +
          8 * ((((s n - x) / s1 n) ^ 2 + w n / s1 n ^ 2) / M) := by
  obtain ⟨K0, hK0, hZ⟩ := zero_hole hC0
  obtain ⟨K1, hK1, hH⟩ := h_hole C0 hC0
  obtain ⟨C, n1', hC, hP⟩ := hole_sum_asymp hC0 hc0
  refine ⟨K0 + 2 * K1, C, max n1' (max (3 * C0 + 2) (max (4 * C0 * Real.exp C0) 3)), by positivity, hC, ?_⟩
  intro s s1 s2 s3 w w1 w2 θ hs hw hs0 n M x Wb hx n1 hM3 hMn hx1 hx2 hWb hWbc hθ hcos hu
  have hn1' : n1' ≤ (n : ℝ) := le_trans (le_max_left _ _) n1
  have hn2 : 3 * C0 + 2 ≤ (n : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) n1
  have hn3 : 4 * C0 * Real.exp C0 ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) n1
  have hn : (3 : ℝ) ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) n1
  have hM3' : (3 : ℝ) ≤ M := by exact_mod_cast hM3
  have hM1 : 1 ≤ M := by omega
  have hMr : (M : ℝ) > 0 := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨hgi, hg⟩ := hZ s s1 s2 s3 x n M hs hn2 hn3 hn hx1 hx2 hcos hM3 hMn
  obtain ⟨G, hGc, hGe, hGi, hGb⟩ := hH hs hs0 hx n M (by exact_mod_cast hn) hMn hx1 hx2
  have hpair := hP s s1 s2 s3 w w1 w2 θ hs hw n M x Wb hn1' hM1 (by linarith) hx1 hx2 hWb hWbc hθ hcos hu
  have hsn : s n ≠ x := by
    intro h
    apply hcos
    rw [h, sub_self, zero_div]
    simp
  have hσ : 0 < s1 n := hs.pos n (by linarith)
  -- identification of the nodes
  have hF : ∀ y, realLogT x y = Real.log |x - y| + hfun x y := by intro y; unfold hfun; ring
  have hGn : G (s n) = hfun x (s n) := hGe _ (hs0 n (by linarith)).le hsn
  have hGp : ∀ m ∈ Finset.Icc 1 M, G (s ((n : ℝ) + m)) = hfun x (s ((n : ℝ) + m)) ∧
      G (s ((n : ℝ) - m)) = hfun x (s ((n : ℝ) - m)) := by
    intro m hm
    have hm' := Finset.mem_Icc.mp hm
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm'.1
    have hmM' : (m : ℝ) ≤ M := by exact_mod_cast hm'.2
    obtain ⟨h1, h2⟩ := node_ne hs hn hMn hx1 hx2 hm'.1 hm'.2
    exact ⟨hGe _ (hs0 _ (by linarith)).le h1, hGe _ (hs0 _ (by linarith)).le h2⟩
  -- integrals
  have ha1 : (1 : ℝ) ≤ (n : ℝ) - M - 1 / 2 := by linarith
  have hb1 : (1 : ℝ) ≤ (n : ℝ) + M + 1 / 2 := by linarith
  rw [show (n : ℝ) - ((M : ℝ) + 1 / 2) = (n : ℝ) - M - 1 / 2 by ring,
    show (n : ℝ) + ((M : ℝ) + 1 / 2) = (n : ℝ) + M + 1 / 2 by ring] at hgi
  have hgi' : IntervalIntegrable (fun t => Real.log |x - s t|) volume ((n : ℝ) - M - 1 / 2) ((n : ℝ) + M + 1 / 2) := by
    have := hgi.const_mul (1 / 2 : ℝ)
    refine this.congr_ae ?_
    refine Filter.Eventually.of_forall (fun t => ?_)
    show 1 / 2 * Real.log ((s t - x) ^ 2) = Real.log |x - s t|
    rw [log_sq_eq]; ring
  have hhi := hfun_s_intervalIntegrable hs hs0 hGc hGe (a := (n : ℝ) - M - 1 / 2) (b := (n : ℝ) + M + 1 / 2) ha1 hb1
  have hFi : IntervalIntegrable (fun t => realLogT x (s t)) volume ((n : ℝ) - M - 1 / 2) ((n : ℝ) + M + 1 / 2) := by
    refine (hgi'.add hhi).congr_ae ?_
    exact Filter.Eventually.of_forall (fun t => (hF (s t)).symm)
  refine ⟨hFi, ?_⟩
  have hint : ∫ t in ((n : ℝ) - M - 1 / 2)..((n : ℝ) + M + 1 / 2), realLogT x (s t) =
      (1 / 2) * (∫ t in ((n : ℝ) - ((M : ℝ) + 1 / 2))..((n : ℝ) + ((M : ℝ) + 1 / 2)), Real.log ((s t - x) ^ 2)) +
        ∫ t in ((n : ℝ) - M - 1 / 2)..((n : ℝ) + M + 1 / 2), G (s t) := by
    rw [← int_hfun_eq hs hs0 hGe ha1 hb1, show (n : ℝ) - ((M : ℝ) + 1 / 2) = (n : ℝ) - M - 1 / 2 by ring,
      show (n : ℝ) + ((M : ℝ) + 1 / 2) = (n : ℝ) + M + 1 / 2 by ring, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_congr (fun t _ => ?_)
      rw [hF, log_sq_eq]; ring
    · exact hgi'.congr_ae (Filter.Eventually.of_forall (fun t => by
        show Real.log |x - s t| = 1 / 2 * Real.log ((s t - x) ^ 2)
        rw [log_sq_eq]; ring))
    · exact hhi
  have hsum : 2 * (realLogT x (s n) + ∑ m ∈ Finset.Icc 1 M, (realLogT x (s ((n : ℝ) + m)) + realLogT x (s ((n : ℝ) - m)))) =
      (Real.log ((s n - x) ^ 2) + ∑ m ∈ Finset.Icc 1 M, (Real.log ((s ((n : ℝ) + m) - x) ^ 2) +
            Real.log ((s ((n : ℝ) - m) - x) ^ 2))) +
      2 * (G (s n) + ∑ m ∈ Finset.Icc 1 M, (G (s ((n : ℝ) + m)) + G (s ((n : ℝ) - m)))) := by
    have key : ∀ m ∈ Finset.Icc 1 M, 2 * (realLogT x (s ((n : ℝ) + m)) + realLogT x (s ((n : ℝ) - m))) =
        (Real.log ((s ((n : ℝ) + m) - x) ^ 2) + Real.log ((s ((n : ℝ) - m) - x) ^ 2)) +
        2 * (G (s ((n : ℝ) + m)) + G (s ((n : ℝ) - m))) := by
      intro m hm
      rw [(hGp m hm).1, (hGp m hm).2, hF (s ((n : ℝ) + m)), hF (s ((n : ℝ) - m)), log_sq_eq, log_sq_eq]; ring
    rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib, mul_add (2 : ℝ) (G (s n)),
      ← Finset.mul_sum, hGn, hF (s n), log_sq_eq]
    ring
  have hlog := log_four_sin_sq (a := 2 * π * Real.sqrt (w n / s1 n ^ 2)) hcos
  rw [hsum, hint]
  have hz1 := abs_le.mp hg
  have hz2 := abs_le.mp hGb
  have hp := abs_le.mp hpair
  have hbd : 0 ≤ (1 + Real.log n) / n := div_nonneg (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ n by linarith)]) hn0.le
  have hbd2 : 0 ≤ (M * s1 n ^ 2 + M * s1 n / n + s1 n) := by positivity
  have hK1' : K1 * (M * s1 n ^ 2 + M * s1 n / n + s1 n) ≥ 0 := by positivity
  have hK0' : K0 * ((1 + Real.log n) / n) ≥ 0 := by positivity
  rw [abs_le]
  constructor <;> nlinarith only [hz1.1, hz1.2, hz2.1, hz2.2, hp.1, hp.2, hlog, hK1', hK0', hbd, hbd2, hK0, hK1]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.hole_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hole_glue

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
