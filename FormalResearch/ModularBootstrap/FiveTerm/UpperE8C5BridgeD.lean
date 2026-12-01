module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperPairTaylor

/-!
# FIVE-U package E8, part 83: Taylor bounds for the difference of two weights near an integer-data point

`bridge_D_bounds` (pure analysis): let `D` be twice differentiable on `[N/2, 3N/2]` with `|D''| ≤ M` there and
`|D(k)| ≤ E` at the integers `N/2 < k ≤ N`.  Then for `1 ≤ L`, `4L < N`:
`|D'(N)| ≤ 2E/L + 2ML` and, for `0 ≤ s ≤ L`, `|D'(N+s) - D'(N)| ≤ M s` and `|D(N+s)| ≤ 3E + (5/2) M L²`.
(Taylor from the left at the integer `N - ⌈L⌉`, then from the right.)  This is the Landau-Kolmogorov step of the smooth bridge
between the mid weight and the sharp weight (route B2).  Class: proved.
-/

@[expose] public section

open Set

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm

lemma bridge_D_bounds {D D1 D2 : ℝ → ℝ} {N : ℕ} {L M E : ℝ}
    (hd0 : ∀ a ∈ Icc ((N : ℝ) / 2) (3 * (N : ℝ) / 2), HasDerivAt D (D1 a) a)
    (hd1 : ∀ a ∈ Icc ((N : ℝ) / 2) (3 * (N : ℝ) / 2), HasDerivAt D1 (D2 a) a)
    (hb : ∀ a ∈ Icc ((N : ℝ) / 2) (3 * (N : ℝ) / 2), |D2 a| ≤ M) (hM : 0 ≤ M)
    (hint : ∀ k : ℕ, (N : ℝ) < 2 * k → k ≤ N → |D k| ≤ E)
    (hL1 : 1 ≤ L) (hLN : 4 * L < N) :
    |D1 N| ≤ 2 * E / L + 2 * M * L ∧ (∀ s ∈ Icc 0 L, |D1 (N + s) - D1 N| ≤ M * s) ∧
      ∀ s ∈ Icc 0 L, |D (N + s)| ≤ 3 * E + 5 / 2 * M * L ^ 2 := by
  have hN4 : (4 : ℝ) < N := by linarith
  have hL0 : 0 < L := by linarith
  have hDN : |D N| ≤ E := hint N (by linarith) le_rfl
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hDN
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ⌈L⌉₊ := ⟨_, rfl⟩
  have hj1 : L ≤ j := hj ▸ Nat.le_ceil L
  have hj2 : (j : ℝ) < L + 1 := hj ▸ Nat.ceil_lt_add_one hL0.le
  have hj3 : (j : ℝ) ≤ 2 * L := by linarith
  have hjN : 2 * (j : ℝ) < N := by linarith
  have hjle : j ≤ N := by
    have : (j : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hk : ((N - j : ℕ) : ℝ) = N - j := Nat.cast_sub hjle
  have hDk : |D ((N - j : ℕ) : ℝ)| ≤ E := hint (N - j) (by rw [hk]; linarith) (Nat.sub_le _ _)
  rw [hk] at hDk
  have memI : ∀ x ∈ Icc (-(j : ℝ)) j, (N : ℝ) + x ∈ Icc ((N : ℝ) / 2) (3 * (N : ℝ) / 2) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hTay := taylor2_symm (φ := fun t => D (N + t)) (φ1 := fun t => D1 (N + t)) (φ2 := fun t => D2 (N + t))
    (L := j) (B := M)
    (fun x hx => (hd0 _ (memI x hx)).comp_const_add (N : ℝ) x)
    (fun x hx => (hd1 _ (memI x hx)).comp_const_add (N : ℝ) x)
    (fun x hx => hb _ (memI x hx))
  have h1 : |D1 N| ≤ 2 * E / L + 2 * M * L := by
    have hT := hTay (-(j : ℝ)) ⟨by linarith, by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]⟩
    simp only [add_zero, neg_sq] at hT
    rw [show (N : ℝ) + -(j : ℝ) = N - j by ring] at hT
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have e : (j : ℝ) * D1 N = (D (N - j) - D N + j * D1 N) - D (N - j) + D N := by ring
    have hjD : (j : ℝ) * |D1 N| ≤ 2 * E + M * (j : ℝ) ^ 2 / 2 := by
      rw [← abs_of_nonneg hj0, ← abs_mul, abs_of_nonneg hj0, e]
      have hT' : |D (N - j) - D N - -(j : ℝ) * D1 N| ≤ M * (j : ℝ) ^ 2 / 2 := hT
      have h3 := abs_add_le (D (N - j) - D N + j * D1 N - D (N - j)) (D N)
      have h4 := abs_sub (D (N - j) - D N + j * D1 N) (D (N - j))
      have h5 : D (N - j) - D N - -(j : ℝ) * D1 N = D (N - j) - D N + j * D1 N := by ring
      rw [h5] at hT'
      linarith only [h3, h4, hT', hDk, hDN]
    have hA := abs_nonneg (D1 N)
    have hjj : (j : ℝ) ^ 2 ≤ 4 * L ^ 2 := by nlinarith only [hj3, hj0]
    have hLj : L * |D1 N| ≤ 2 * E + 2 * M * L ^ 2 := by
      nlinarith only [hjD, hj1, hA, mul_le_mul_of_nonneg_left hjj hM]
    rw [show 2 * E / L + 2 * M * L = (2 * E + 2 * M * L ^ 2) / L by field_simp]
    rw [le_div_iff₀ hL0]
    linarith only [hLj]
  refine ⟨h1, fun s hs => ?_, fun s hs => ?_⟩
  · have := bound_of_deriv_bound (g := fun x => D1 (N + x) - D1 N) (g' := fun x => D2 (N + x)) (L := L)
      (Bc := M) (k := 0)
      (fun y hy => ((hd1 _ (memI y ⟨by linarith [hy.1], by linarith [hy.2]⟩)).comp_const_add (N : ℝ) y).sub_const _)
      (by simp) (fun y hy => by simpa using hb _ (memI y ⟨by linarith [hy.1], by linarith [hy.2]⟩)) s hs
    simpa using this
  · have hT := hTay s ⟨by linarith [hs.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)], by linarith [hs.2]⟩
    simp only [add_zero] at hT
    have hs2 : s ^ 2 ≤ L ^ 2 := by nlinarith only [hs.1, hs.2]
    have hsD : s * |D1 N| ≤ L * (2 * E / L + 2 * M * L) := by
      exact mul_le_mul hs.2 h1 (abs_nonneg _) hL0.le
    have e2 : L * (2 * E / L + 2 * M * L) = 2 * E + 2 * M * L ^ 2 := by field_simp
    have h5 : |s * D1 N| ≤ 2 * E + 2 * M * L ^ 2 := by
      rw [abs_mul, abs_of_nonneg hs.1]; linarith only [hsD, e2]
    have h6 : M * s ^ 2 / 2 ≤ M * L ^ 2 / 2 := by nlinarith only [mul_le_mul_of_nonneg_left hs2 hM]
    have h7 := abs_add_le (D (N + s) - D N - s * D1 N) (D N + s * D1 N)
    have h8 := abs_add_le (D N) (s * D1 N)
    have e3 : D (N + s) - D N - s * D1 N + (D N + s * D1 N) = D (N + s) := by ring
    rw [e3] at h7
    linarith only [h7, h8, hT, hDN, h5, h6]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.bridge_D_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bridge_D_bounds

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
