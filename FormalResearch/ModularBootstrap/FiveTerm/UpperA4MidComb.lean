module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Comb

/-!
# FIVE-U assembly A4: the comb at a point of the cell, lower bound

`comb_pt_lower`: `comb_log_site` with the node replaced by a point `x` of the cell `s(n-1/2) ≤ x ≤ s(n+1/2)`, as a one-sided
statement.  The near pair sum of `pair_drift` at `x` is at least the equispaced comb
`∑_{m=1}^M [log(1+W/(m+ς)²) + log(1+W/(m-ς)²)]`, `W = w(n)/s'(n)²`, `ς = (s(n)-x)/s'(n)`, up to
`C (W_b/n + ∑ J_m/m²)`, and the remaining sites only add non-negative terms.  Class: proved.
-/

@[expose] public section

open Finset
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm

theorem comb_pt_lower {C0 c0 : ℝ} (hC0 : 0 ≤ C0) (hc0 : 1 ≤ c0) :
    ∃ C n1 : ℝ, 0 ≤ C ∧ ∀ (s s1 s2 s3 w w1 w2 : ℝ → ℝ) (e : ℕ → ℝ),
      ScaleHyp s s1 s2 s3 C0 → WeightHyp w w1 w2 C0 →
      ∀ (n M L : ℕ) (Wb x : ℝ) (J : ℕ → ℝ), n1 ≤ (n : ℝ) → 1 ≤ M → 2 * M ≤ n → n + M ≤ L → w n / s1 n ^ 2 ≤ Wb →
        Wb ≤ c0 → s ((n : ℝ) - 1 / 2) ≤ x → x ≤ s ((n : ℝ) + 1 / 2) → (∀ m ∈ Icc 1 M, 0 ≤ J m) →
        (∀ m ∈ Icc 1 M, |e (n + m) ^ 2 - w ((n + m : ℕ) : ℝ)| ≤ J m * s1 n ^ 2 ∧
          |e (n - m) ^ 2 - w ((n - m : ℕ) : ℝ)| ≤ J m * s1 n ^ 2) →
        ∑ m ∈ Icc 1 M,
            (Real.log (1 + (w n / s1 n ^ 2) / ((m : ℝ) + (s n - x) / s1 n) ^ 2) +
              Real.log (1 + (w n / s1 n ^ 2) / ((m : ℝ) - (s n - x) / s1 n) ^ 2)) ≤
          ∑ k ∈ (Icc 2 L).erase n, Real.log (1 + e k ^ 2 / (s k - x) ^ 2) +
            C * (Wb / n + ∑ m ∈ Icc 1 M, J m / (m : ℝ) ^ 2) := by
  obtain ⟨C1, n1, hC1, hP⟩ := pair_drift (C0 := C0) (c0 := c0) hC0 hc0
  refine ⟨2 * C1, max n1 4, by positivity, ?_⟩
  intro s s1 s2 s3 w w1 w2 e hs hw n M L Wb x J hn hM1 hMn hnL hW hWc hx1 hx2 hJ0 hJ
  have hn4 : (4 : ℝ) ≤ n := (le_max_right _ _).trans hn
  have hn1 : n1 ≤ (n : ℝ) := (le_max_left _ _).trans hn
  have hn4' : 4 ≤ n := by exact_mod_cast hn4
  have hMn' : 2 * (M : ℝ) ≤ n := by exact_mod_cast hMn
  set f : ℕ → ℝ := fun k => Real.log (1 + e k ^ 2 / (s k - x) ^ 2) with hf
  have hfn : ∀ k, 0 ≤ f k := fun k => by
    have : 0 ≤ e k ^ 2 / (s k - x) ^ 2 := by positivity
    exact Real.log_nonneg (by linarith only [this])
  have hsplit := sum_erase_split f (n := n) (M := M) (L := L) (by omega) hnL (by omega)
  have hfar0 : 0 ≤ ∑ k ∈ ((Icc 2 L).erase n).filter (fun k => ¬ (n ≤ k + M ∧ k ≤ n + M)), f k :=
    sum_nonneg fun k _ => hfn k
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
  have hpd := hP s s1 s2 s3 w w1 w2 θ hs hw n M x Wb hn1 hM1 hMn' hx1 hx2 hW hWc (by
    intro m hm
    obtain ⟨hm1, hm2⟩ := mem_Icc.mp hm
    rw [c1 m, c2 m (by omega)]
    exact ⟨hθ1 _ (by omega), hθ1 _ (by omega)⟩)
  have hnear : ∑ m ∈ Icc 1 M, (f (n + m) + f (n - m)) = ∑ m ∈ Icc 1 M,
      (Real.log (1 + w ((n : ℝ) + m) * (1 + θ ((n : ℝ) + m)) / (s ((n : ℝ) + m) - x) ^ 2) +
        Real.log (1 + w ((n : ℝ) - m) * (1 + θ ((n : ℝ) - m)) / (s ((n : ℝ) - m) - x) ^ 2)) := by
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨hm1, hm2⟩ := mem_Icc.mp hm
    rw [c1 m, c2 m (by omega), hθnat _ (by omega), hθnat _ (by omega)]
  have hjump : ∑ m ∈ Icc 1 M,
      (w ((n : ℝ) + m) * |θ ((n : ℝ) + m)| + w ((n : ℝ) - m) * |θ ((n : ℝ) - m)|) / (s1 n ^ 2 * (m : ℝ) ^ 2) ≤
      2 * ∑ m ∈ Icc 1 M, J m / (m : ℝ) ^ 2 := by
    have hs1 : 0 < s1 n := hs.pos n (by linarith)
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
  rw [← hnear] at hpd
  have hjC : C1 * ∑ m ∈ Icc 1 M,
      (w ((n : ℝ) + m) * |θ ((n : ℝ) + m)| + w ((n : ℝ) - m) * |θ ((n : ℝ) - m)|) / (s1 n ^ 2 * (m : ℝ) ^ 2) ≤
      C1 * (2 * ∑ m ∈ Icc 1 M, J m / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hjump hC1
  have hWb : 0 ≤ Wb / n := by
    have hwn : 0 < w n := hw.pos n (by linarith)
    have : 0 ≤ Wb := (div_nonneg hwn.le (sq_nonneg _)).trans hW
    positivity
  have hJs : 0 ≤ ∑ m ∈ Icc 1 M, J m / (m : ℝ) ^ 2 := sum_nonneg fun m hm => div_nonneg (hJ0 m hm) (by positivity)
  have hCW : C1 * Wb / n = C1 * (Wb / n) := by ring
  have := (abs_le.1 hpd).1
  rw [hsplit]
  have h2 : C1 * (2 * ∑ m ∈ Icc 1 M, J m / (m : ℝ) ^ 2) = 2 * C1 * ∑ m ∈ Icc 1 M, J m / (m : ℝ) ^ 2 := by ring
  have h3 : 2 * C1 * (Wb / ↑n + ∑ m ∈ Icc 1 M, J m / (m : ℝ) ^ 2) = 2 * C1 * (Wb / ↑n) + 2 * C1 * ∑ m ∈ Icc 1 M, J m / (m : ℝ) ^ 2 := by ring
  nlinarith [mul_nonneg hC1 hWb, mul_nonneg hC1 hJs, hfar0]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.comb_pt_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms comb_pt_lower

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
