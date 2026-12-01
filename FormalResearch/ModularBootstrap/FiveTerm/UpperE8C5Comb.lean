module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5CombAlg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperPairDrift

/-!
# FIVE-U package E8, part 44: the comb lemma (step C5.3, 2)

For a scale `s` and weight `w` (`ScaleHyp`, `WeightHyp`), widths `e_k` with `|e_k² - w(k)| ≤ J s'(n)²` for `|k - n| ≤ M`, and
`W = w(n)/s'(n)²`: the comb sum `∑_{k ∈ [2,L] \ {n}} log(1 + e_k²/(s_n - s_k)²)` equals `2 log(sinh(π√W)/(π√W))` up to
`C (W_b/n + J) + 4 W_b/(M+1)` plus the explicit far-site sum `∑_{|k-n| > M} e_k²/(s_n - s_k)²`.
It is `pair_drift` (at the node `x = s(n)`) followed by Euler's product (`euler_sinh_bounds`).  Class: proved.
-/

@[expose] public section

open Finset
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm

lemma log_one_add_le' {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ x := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)
  linarith only [this]

theorem comb_log_site {C0 c0 : ℝ} (hC0 : 0 ≤ C0) (hc0 : 1 ≤ c0) :
    ∃ C n1 : ℝ, 0 ≤ C ∧ ∀ (s s1 s2 s3 w w1 w2 : ℝ → ℝ) (e : ℕ → ℝ),
      ScaleHyp s s1 s2 s3 C0 → WeightHyp w w1 w2 C0 →
      ∀ (n M L : ℕ) (Wb : ℝ) (J : ℕ → ℝ), n1 ≤ (n : ℝ) → 2 * M ≤ n → n + M ≤ L → w n / s1 n ^ 2 ≤ Wb →
        Wb ≤ c0 → (∀ m ∈ Icc 1 M, 0 ≤ J m) →
        (∀ m ∈ Icc 1 M, |e (n + m) ^ 2 - w ((n + m : ℕ) : ℝ)| ≤ J m * s1 n ^ 2 ∧
          |e (n - m) ^ 2 - w ((n - m : ℕ) : ℝ)| ≤ J m * s1 n ^ 2) →
        |∑ k ∈ (Icc 2 L).erase n, Real.log (1 + e k ^ 2 / (s n - s k) ^ 2) -
            2 * Real.log (Real.sinh (π * Real.sqrt (w n / s1 n ^ 2)) / (π * Real.sqrt (w n / s1 n ^ 2)))| ≤
          C * (Wb / n + ∑ m ∈ Icc 1 M, J m / (m : ℝ) ^ 2) + 4 * Wb / ((M : ℝ) + 1) +
            ∑ k ∈ ((Icc 2 L).erase n).filter (fun k => ¬ (n ≤ k + M ∧ k ≤ n + M)),
              e k ^ 2 / (s n - s k) ^ 2 := by
  obtain ⟨C1, n1, hC1, hP⟩ := pair_drift (C0 := C0) (c0 := c0) hC0 hc0
  refine ⟨4 * C1, max n1 4, by positivity, ?_⟩
  intro s s1 s2 s3 w w1 w2 e hs hw n M L Wb J hn hMn hnL hW hWc hJ0 hJ
  have hJs : 0 ≤ ∑ m ∈ Icc 1 M, J m / (m : ℝ) ^ 2 :=
    sum_nonneg fun m hm => div_nonneg (hJ0 m hm) (by positivity)
  have hn4 : (4 : ℝ) ≤ n := (le_max_right _ _).trans hn
  have hn1 : n1 ≤ (n : ℝ) := (le_max_left _ _).trans hn
  have hn4' : 4 ≤ n := by exact_mod_cast hn4
  have hn0 : (0 : ℝ) < n := by linarith
  have hs1 : 0 < s1 n := hs.pos n (by linarith)
  have hwn : 0 < w n := hw.pos n (by linarith)
  set W : ℝ := w n / s1 n ^ 2 with hWdef
  have hW0 : 0 < W := by positivity
  set t : ℝ := Real.sqrt W with htdef
  have ht : 0 < t := Real.sqrt_pos.mpr hW0
  have ht2 : t ^ 2 = W := Real.sq_sqrt hW0.le
  set f : ℕ → ℝ := fun k => Real.log (1 + e k ^ 2 / (s n - s k) ^ 2) with hf
  have hfn : ∀ k, 0 ≤ f k := fun k => by
    have : 0 ≤ e k ^ 2 / (s n - s k) ^ 2 := by positivity
    exact Real.log_nonneg (by linarith only [this])
  have hfle : ∀ k, f k ≤ e k ^ 2 / (s n - s k) ^ 2 := fun k => log_one_add_le' (by positivity)
  have hsplit := sum_erase_split f (n := n) (M := M) (L := L) (by omega) hnL (by omega)
  have hfar : ∑ k ∈ ((Icc 2 L).erase n).filter (fun k => ¬ (n ≤ k + M ∧ k ≤ n + M)), f k ≤
      ∑ k ∈ ((Icc 2 L).erase n).filter (fun k => ¬ (n ≤ k + M ∧ k ≤ n + M)), e k ^ 2 / (s n - s k) ^ 2 :=
    sum_le_sum fun k _ => hfle k
  have hfar0 : 0 ≤ ∑ k ∈ ((Icc 2 L).erase n).filter (fun k => ¬ (n ≤ k + M ∧ k ≤ n + M)), f k :=
    sum_nonneg fun k _ => hfn k
  show |∑ k ∈ (Icc 2 L).erase n, f k - 2 * Real.log (Real.sinh (π * t) / (π * t))| ≤ _
  rw [hsplit]
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    simp only [Icc_eq_empty_of_lt (show 0 < 1 by norm_num), sum_empty, zero_add, Nat.cast_zero] at *
    have hl := euler_log_le t ht
    rw [ht2] at hl
    have : (0 : ℝ) ≤ 4 * Wb / (0 + 1) := by
      have : 0 ≤ Wb := hW0.le.trans hW
      positivity
    have h4 : 4 * Wb / (0 + 1) = 4 * Wb := by norm_num
    have hJn : 0 ≤ 4 * C1 * (Wb / n) := by
      have : 0 ≤ Wb := hW0.le.trans hW
      positivity
    rw [abs_le]
    constructor <;> nlinarith only [hl.1, hl.2, hfar0, hfar, hW, h4, hJn]
  · -- main case
    have hM1 : 1 ≤ M := hM
    have hMn' : 2 * (M : ℝ) ≤ n := by exact_mod_cast hMn
    -- cell condition at the node
    have hcell1 : s ((n : ℝ) - 1 / 2) ≤ s n := by
      obtain ⟨ξ, hξ, hd⟩ := hs.mvt (a := (n : ℝ) - 1 / 2) (b := n) (by linarith) (by linarith)
      have := hs.pos ξ (by linarith [hξ.1])
      nlinarith only [hd, this]
    have hcell2 : s n ≤ s ((n : ℝ) + 1 / 2) := by
      obtain ⟨ξ, hξ, hd⟩ := hs.mvt (a := (n : ℝ)) (b := (n : ℝ) + 1 / 2) (by linarith) (by linarith)
      have := hs.pos ξ (by linarith [hξ.1])
      nlinarith only [hd, this]
    set θ : ℝ → ℝ := fun x => e ⌊x⌋₊ ^ 2 / w x - 1 with hθdef
    have hθnat : ∀ j : ℕ, 1 ≤ j → w (j : ℝ) * (1 + θ (j : ℝ)) = e j ^ 2 := by
      intro j hj
      have : 0 < w (j : ℝ) := hw.pos _ (by exact_mod_cast hj)
      simp only [hθdef, Nat.floor_natCast]
      field_simp
      ring
    have hθ1 : ∀ j : ℕ, 1 ≤ j → 0 ≤ 1 + θ (j : ℝ) := by
      intro j hj
      have : 0 < w (j : ℝ) := hw.pos _ (by exact_mod_cast hj)
      simp only [hθdef, Nat.floor_natCast]
      have : 0 ≤ e j ^ 2 / w (j : ℝ) := by positivity
      linarith only [this]
    have gen : ∀ j : ℕ, 1 ≤ j → w (j : ℝ) * |θ (j : ℝ)| = |e j ^ 2 - w (j : ℝ)| := by
      intro j hj
      have hp := hw.pos (j : ℝ) (by exact_mod_cast hj)
      calc w (j : ℝ) * |θ (j : ℝ)| = |w (j : ℝ) * θ (j : ℝ)| := by rw [abs_mul, abs_of_pos hp]
        _ = _ := by congr 1; linear_combination hθnat j hj
    have c1 : ∀ m : ℕ, (n : ℝ) + m = ((n + m : ℕ) : ℝ) := fun m => by push_cast; ring
    have c2 : ∀ m : ℕ, m ≤ n → (n : ℝ) - m = ((n - m : ℕ) : ℝ) := fun m hm => by rw [Nat.cast_sub hm]
    have hpd := hP s s1 s2 s3 w w1 w2 θ hs hw n M (s n) Wb hn1 hM1 hMn' hcell1 hcell2 hW hWc (by
      intro m hm
      obtain ⟨hm1, hm2⟩ := mem_Icc.mp hm
      rw [c1 m, c2 m (by omega)]
      exact ⟨hθ1 _ (by omega), hθ1 _ (by omega)⟩)
    -- identify the two sums
    have hnear : ∑ m ∈ Icc 1 M, (f (n + m) + f (n - m)) = ∑ m ∈ Icc 1 M,
        (Real.log (1 + w ((n : ℝ) + m) * (1 + θ ((n : ℝ) + m)) / (s ((n : ℝ) + m) - s n) ^ 2) +
          Real.log (1 + w ((n : ℝ) - m) * (1 + θ ((n : ℝ) - m)) / (s ((n : ℝ) - m) - s n) ^ 2)) := by
      refine sum_congr rfl fun m hm => ?_
      obtain ⟨hm1, hm2⟩ := mem_Icc.mp hm
      rw [c1 m, c2 m (by omega), hθnat _ (by omega), hθnat _ (by omega)]
      simp only [hf]
      rw [show (s ((n + m : ℕ) : ℝ) - s n) ^ 2 = (s n - s ((n + m : ℕ) : ℝ)) ^ 2 by ring,
        show (s ((n - m : ℕ) : ℝ) - s n) ^ 2 = (s n - s ((n - m : ℕ) : ℝ)) ^ 2 by ring]
    have hcomb : ∑ m ∈ Icc 1 M,
        (Real.log (1 + (w n / s1 n ^ 2) / ((m : ℝ) + (s n - s n) / s1 n) ^ 2) +
          Real.log (1 + (w n / s1 n ^ 2) / ((m : ℝ) - (s n - s n) / s1 n) ^ 2)) =
        2 * Real.log (eulerP t M) := by
      have := sum_log_eulerP W hW0.le M
      rw [← htdef] at this
      simp only [sub_self, zero_div, add_zero, sub_zero]
      rw [sum_add_distrib, ← hWdef, this]; ring
    have hjump : ∑ m ∈ Icc 1 M,
        (w ((n : ℝ) + m) * |θ ((n : ℝ) + m)| + w ((n : ℝ) - m) * |θ ((n : ℝ) - m)|) / (s1 n ^ 2 * (m : ℝ) ^ 2) ≤
        2 * ∑ m ∈ Icc 1 M, J m / (m : ℝ) ^ 2 := by
      have hterm : ∀ m ∈ Icc 1 M,
          (w ((n : ℝ) + m) * |θ ((n : ℝ) + m)| + w ((n : ℝ) - m) * |θ ((n : ℝ) - m)|) / (s1 n ^ 2 * (m : ℝ) ^ 2) ≤
            2 * (J m / (m : ℝ) ^ 2) := by
        intro m hm
        obtain ⟨hm1, hm2⟩ := mem_Icc.mp hm
        obtain ⟨j1, j2⟩ := hJ m hm
        have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
        have a1 : w ((n : ℝ) + m) * |θ ((n : ℝ) + m)| = |e (n + m) ^ 2 - w ((n + m : ℕ) : ℝ)| := by
          rw [c1 m]; exact gen _ (by omega)
        have a2 : w ((n : ℝ) - m) * |θ ((n : ℝ) - m)| = |e (n - m) ^ 2 - w ((n - m : ℕ) : ℝ)| := by
          rw [c2 m (by omega)]; exact gen _ (by omega)
        rw [a1, a2, div_le_iff₀ (by positivity)]
        have : 2 * (J m / (m : ℝ) ^ 2) * (s1 n ^ 2 * (m : ℝ) ^ 2) = 2 * (J m * s1 n ^ 2) := by
          field_simp
        rw [this]; linarith only [j1, j2]
      calc _ ≤ ∑ m ∈ Icc 1 M, 2 * (J m / (m : ℝ) ^ 2) := sum_le_sum hterm
        _ = 2 * ∑ m ∈ Icc 1 M, J m / (m : ℝ) ^ 2 := by rw [mul_sum]
    rw [hnear] at *
    have hg := euler_log_gap t ht hM1
    rw [ht2] at hg
    have hWb0 : 0 ≤ Wb := hW0.le.trans hW
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
    have hgap : W / M ≤ 2 * Wb / ((M : ℝ) + 1) := by
      rw [div_le_div_iff₀ hM0 (by positivity)]
      have hM1r : (1 : ℝ) ≤ M := by exact_mod_cast hM1
      nlinarith only [hW, hM0, hW0, mul_le_mul_of_nonneg_left hM1r hW0.le, mul_le_mul_of_nonneg_right hW hM0.le]
    rw [hcomb] at hpd
    have hjC : C1 * ∑ m ∈ Icc 1 M,
        (w ((n : ℝ) + m) * |θ ((n : ℝ) + m)| + w ((n : ℝ) - m) * |θ ((n : ℝ) - m)|) / (s1 n ^ 2 * (m : ℝ) ^ 2) ≤
        C1 * (2 * ∑ m ∈ Icc 1 M, J m / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hjump hC1
    rw [abs_le] at hpd ⊢
    have e1 : C1 * Wb / n ≤ 4 * C1 * (Wb / n) := by
      have : 0 ≤ C1 * Wb / n := by positivity
      have h2 : C1 * Wb / n = C1 * (Wb / n) := by ring
      nlinarith only [h2, hC1, this, show 0 ≤ C1 * (Wb / n) by positivity]
    have e2 : 4 * C1 * (Wb / n + ∑ m ∈ Icc 1 M, J m / (m : ℝ) ^ 2) =
        4 * C1 * (Wb / n) + 4 * C1 * ∑ m ∈ Icc 1 M, J m / (m : ℝ) ^ 2 := by ring
    have e3 : 2 * Wb / ((M : ℝ) + 1) * 2 = 4 * Wb / ((M : ℝ) + 1) := by ring
    have e4 : C1 * ∑ m ∈ Icc 1 M, J m / (m : ℝ) ^ 2 ≥ 0 := by positivity
    have e5 : C1 * (2 * ∑ m ∈ Icc 1 M, J m / (m : ℝ) ^ 2) = 2 * (C1 * ∑ m ∈ Icc 1 M, J m / (m : ℝ) ^ 2) := by ring
    constructor <;> linarith only [hpd.1, hpd.2, hjC, hg.1, hg.2, hgap, hfar, hfar0, e1, e2, e3, e4, e5]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.comb_log_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms comb_log_site

/-- The comb with a single jump level `J` (per-site form: `comb_log_site`). -/
theorem comb_log {C0 c0 : ℝ} (hC0 : 0 ≤ C0) (hc0 : 1 ≤ c0) :
    ∃ C n1 : ℝ, 0 ≤ C ∧ ∀ (s s1 s2 s3 w w1 w2 : ℝ → ℝ) (e : ℕ → ℝ),
      ScaleHyp s s1 s2 s3 C0 → WeightHyp w w1 w2 C0 →
      ∀ (n M L : ℕ) (Wb J : ℝ), n1 ≤ (n : ℝ) → 2 * M ≤ n → n + M ≤ L → w n / s1 n ^ 2 ≤ Wb → Wb ≤ c0 → 0 ≤ J →
        (∀ m ∈ Icc 1 M, |e (n + m) ^ 2 - w ((n + m : ℕ) : ℝ)| ≤ J * s1 n ^ 2 ∧
          |e (n - m) ^ 2 - w ((n - m : ℕ) : ℝ)| ≤ J * s1 n ^ 2) →
        |∑ k ∈ (Icc 2 L).erase n, Real.log (1 + e k ^ 2 / (s n - s k) ^ 2) -
            2 * Real.log (Real.sinh (π * Real.sqrt (w n / s1 n ^ 2)) / (π * Real.sqrt (w n / s1 n ^ 2)))| ≤
          C * (Wb / n + J) + 4 * Wb / ((M : ℝ) + 1) +
            ∑ k ∈ ((Icc 2 L).erase n).filter (fun k => ¬ (n ≤ k + M ∧ k ≤ n + M)),
              e k ^ 2 / (s n - s k) ^ 2 := by
  obtain ⟨C, n1, hC, h⟩ := comb_log_site (C0 := C0) hC0 hc0
  refine ⟨2 * C, max n1 4, by positivity, ?_⟩
  intro s s1 s2 s3 w w1 w2 e hs hw n M L Wb J hn hMn hnL hW hWc hJ0 hJ
  have hn1 : n1 ≤ (n : ℝ) := (le_max_left _ _).trans hn
  have hn4 : (4 : ℝ) ≤ n := (le_max_right _ _).trans hn
  have h1 := h s s1 s2 s3 w w1 w2 e hs hw n M L Wb (fun _ => J) hn1 hMn hnL hW hWc (fun _ _ => hJ0) hJ
  have h2 : ∑ m ∈ Icc 1 M, J / (m : ℝ) ^ 2 ≤ 2 * J := by
    have : ∑ m ∈ Icc 1 M, J / (m : ℝ) ^ 2 = J * ∑ m ∈ Icc 1 M, 1 / (m : ℝ) ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun m _ => by ring
    rw [this]
    nlinarith only [sum_inv_sq_le_two M, hJ0]
  have hWb : 0 ≤ Wb / n := by
    have hwn : 0 < w n := hw.pos n (by linarith)
    have : 0 ≤ Wb := (div_nonneg hwn.le (sq_nonneg _)).trans hW
    positivity
  refine h1.trans ?_
  have : C * (Wb / n + ∑ m ∈ Icc 1 M, J / (m : ℝ) ^ 2) ≤ 2 * C * (Wb / n + J) := by
    have e1 : C * (Wb / n + ∑ m ∈ Icc 1 M, J / (m : ℝ) ^ 2) ≤ C * (Wb / n + 2 * J) :=
      mul_le_mul_of_nonneg_left (by linarith only [h2]) hC
    have e2 : C * (Wb / n + 2 * J) ≤ 2 * C * (Wb / n + J) := by
      nlinarith only [mul_nonneg hC hWb, hC, hJ0, mul_nonneg hC hJ0]
    exact e1.trans e2
  linarith only [this]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.comb_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms comb_log

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
