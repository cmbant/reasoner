module

public import Mathlib

/-!
# Midpoint sums of convex decreasing functions (phase-free)

For `φ` differentiable on `[a, ∞)` with monotone derivative `φ'` (so `φ` is convex there) and `φ' ≤ 0`
(`φ` nonincreasing), the unit-cell midpoint sums with cell centres `a + 1/2 + j` satisfy

`0 ≤ ∫_a^{a+n} φ - Σ_{j<n} φ(a + 1/2 + j) ≤ (φ(a) - φ(a + 1/2))/2`   (`tail_midpoint`),

uniformly in `n`: the cell defects telescope (`Hermite–Hadamard` per cell, then `δ²φ` summed), so the bound is
the *boundary slope*, not a sum of second-derivative suprema.  Used for the tail comparison
`Σ_{k>K} 1/(t + m_k)` versus `∫_{K+1/4}^∞ dν/(t + κ ν^{2/3})` of the Airy zeros (E7.6, `pieceTauCoreOf`).
All proved.
-/

@[expose] public section

open Set MeasureTheory intervalIntegral

namespace FormalResearch.Special

section Convex

variable {φ φ' : ℝ → ℝ} {a : ℝ}

/-- Slope bounds for a function with monotone derivative on `[a,∞)`. -/
lemma slope_bounds (hd : ∀ x, a ≤ x → HasDerivAt φ (φ' x) x) (hm : MonotoneOn φ' (Ici a))
    {x y : ℝ} (hx : a ≤ x) (hxy : x < y) :
    φ' x ≤ (φ y - φ x) / (y - x) ∧ (φ y - φ x) / (y - x) ≤ φ' y := by
  have hc : ContinuousOn φ (Icc x y) := fun t ht =>
    (hd t (hx.trans ht.1)).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope φ φ' hxy hc
    (fun t ht => hd t (hx.trans ht.1.le))
  have h1 : a ≤ ξ := hx.trans hξ.1.le
  exact ⟨hξe ▸ hm (mem_Ici.2 hx) (mem_Ici.2 h1) hξ.1.le,
    hξe ▸ hm (mem_Ici.2 h1) (mem_Ici.2 (hx.trans hxy.le)) hξ.2.le⟩

lemma tangent_le (hd : ∀ x, a ≤ x → HasDerivAt φ (φ' x) x) (hm : MonotoneOn φ' (Ici a))
    {c x : ℝ} (hc : a ≤ c) (hx : a ≤ x) : φ c + φ' c * (x - c) ≤ φ x := by
  rcases lt_trichotomy x c with h | h | h
  · have := (slope_bounds hd hm hx h).2
    rw [div_le_iff₀ (by linarith)] at this
    nlinarith
  · subst h; simp
  · have := (slope_bounds hd hm hc h).1
    rw [le_div_iff₀ (by linarith)] at this
    nlinarith

lemma chord_ge (hd : ∀ x, a ≤ x → HasDerivAt φ (φ' x) x) (hm : MonotoneOn φ' (Ici a))
    {p q x : ℝ} (hp : a ≤ p) (hpx : p ≤ x) (hxq : x ≤ q) (hpq : p < q) :
    φ x ≤ φ p + (φ q - φ p) / (q - p) * (x - p) := by
  rcases hpx.eq_or_lt with h | h
  · subst h; simp
  rcases hxq.eq_or_lt with h' | h'
  · subst h'; field_simp; ring_nf; rfl
  have h1 := (slope_bounds hd hm hp h).2
  have h2 := (slope_bounds hd hm (hp.trans hpx) h').1
  have h3 : (φ x - φ p) / (x - p) ≤ (φ q - φ x) / (q - x) := h1.trans h2
  rw [div_le_div_iff₀ (by linarith) (by linarith)] at h3
  have hqp : 0 < q - p := by linarith
  rw [← sub_nonneg]
  have : φ p + (φ q - φ p) / (q - p) * (x - p) - φ x =
      ((φ q - φ x) * (x - p) - (φ x - φ p) * (q - x)) / (q - p) := by
    field_simp; ring
  rw [this]
  apply div_nonneg _ hqp.le
  nlinarith

lemma affine_integral (A B p : ℝ) :
    ∫ x in p..(p + 1), (A + B * (x - p)) = A + B / 2 := by
  have h1 : IntervalIntegrable (fun _ : ℝ => A) volume p (p + 1) := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun x : ℝ => B * (x - p)) volume p (p + 1) := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [integral_add h1 h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun x : ℝ => x) p]
  simp
  ring

lemma cell_bounds (hd : ∀ x, a ≤ x → HasDerivAt φ (φ' x) x) (hm : MonotoneOn φ' (Ici a))
    {p : ℝ} (hp : a ≤ p) :
    φ (p + 1 / 2) ≤ ∫ x in p..(p + 1), φ x ∧
      ∫ x in p..(p + 1), φ x ≤ (φ p + φ (p + 1)) / 2 := by
  have hcont : ContinuousOn φ (uIcc p (p + 1)) := by
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    exact (hd t (hp.trans ht.1)).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable φ volume p (p + 1) := hcont.intervalIntegrable
  constructor
  · have h := integral_mono_on (by linarith : p ≤ p + 1)
      (by apply Continuous.intervalIntegrable; fun_prop :
        IntervalIntegrable (fun x => (φ (p + 1 / 2) - φ' (p + 1 / 2) / 2) + φ' (p + 1 / 2) * (x - p)) volume p (p + 1))
      hint (fun x hx => by
        have := tangent_le hd hm (c := p + 1 / 2) (x := x) (by linarith) (hp.trans hx.1)
        linarith)
    rw [affine_integral] at h
    linarith
  · have h := integral_mono_on (by linarith : p ≤ p + 1) hint
      (by apply Continuous.intervalIntegrable; fun_prop :
        IntervalIntegrable (fun x => φ p + (φ (p + 1) - φ p) / ((p + 1) - p) * (x - p)) volume p (p + 1))
      (fun x hx => chord_ge hd hm hp hx.1 hx.2 (by linarith))
    have e := affine_integral (φ p) ((φ (p + 1) - φ p) / ((p + 1) - p)) p
    simp only [add_sub_cancel_left, div_one] at h e
    linarith

/-- **Tail midpoint bound.** -/
theorem tail_midpoint (hd : ∀ x, a ≤ x → HasDerivAt φ (φ' x) x) (hm : MonotoneOn φ' (Ici a))
    (hneg : ∀ x, a ≤ x → φ' x ≤ 0) (n : ℕ) :
    0 ≤ (∫ x in a..(a + n), φ x) - ∑ j ∈ Finset.range n, φ (a + 1 / 2 + j) ∧
    (∫ x in a..(a + n), φ x) - ∑ j ∈ Finset.range n, φ (a + 1 / 2 + j) ≤ (φ a - φ (a + 1 / 2)) / 2 := by
  have hint : ∀ p, a ≤ p → IntervalIntegrable φ volume p (p + 1) := by
    intro p hp
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    exact (hd t (hp.trans ht.1)).continuousAt.continuousWithinAt
  -- second-difference telescoping: defect_j ≤ (Δ⁻_{j+1} - Δ⁻_j)/2, Δ⁻_j = φ(a+1/2+j) - φ(a+j)
  have step : ∀ j : ℕ,
      (∫ x in (a + j)..(a + j + 1), φ x) - φ (a + 1 / 2 + j) ≤
        ((φ (a + 1 / 2 + (j + 1 : ℕ)) - φ (a + (j + 1 : ℕ))) - (φ (a + 1 / 2 + j) - φ (a + j))) / 2 := by
    intro j
    have hp : a ≤ a + j := by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
    have hb := (cell_bounds hd hm hp).2
    -- Δ⁺_j ≤ Δ⁻_{j+1}
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h1 := (slope_bounds hd hm (x := a + 1 / 2 + j) (y := a + j + 1) (by linarith) (by linarith)).2
    have h2 := (slope_bounds hd hm (x := a + j + 1) (y := a + 1 / 2 + (j + 1 : ℕ)) (by linarith)
      (by push_cast; linarith)).1
    have e1 : (a + j + 1) - (a + 1 / 2 + j) = 1 / 2 := by ring
    have e2 : (a + 1 / 2 + ((j + 1 : ℕ) : ℝ)) - (a + j + 1) = 1 / 2 := by push_cast; ring
    rw [e1] at h1
    rw [e2] at h2
    have h12 := h1.trans h2
    have e3 : a + ((j + 1 : ℕ) : ℝ) = a + j + 1 := by push_cast; ring
    rw [e3]
    have e4 : (φ (a + j + 1) - φ (a + 1 / 2 + j)) ≤ (φ (a + 1 / 2 + ((j + 1 : ℕ) : ℝ)) - φ (a + j + 1)) := by
      have := h12
      rw [div_le_div_iff_of_pos_right (by norm_num)] at this
      exact this
    have e5 : (a + j) + 1 = a + j + 1 := rfl
    linarith
  -- induction
  have key : ∀ n : ℕ,
      0 ≤ (∫ x in a..(a + n), φ x) - ∑ j ∈ Finset.range n, φ (a + 1 / 2 + j) ∧
      (∫ x in a..(a + n), φ x) - ∑ j ∈ Finset.range n, φ (a + 1 / 2 + j) ≤
        ((φ (a + 1 / 2 + n) - φ (a + n)) - (φ (a + 1 / 2) - φ a)) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hp : a ≤ a + n := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
      have hsplit : (∫ x in a..(a + ((n + 1 : ℕ) : ℝ)), φ x) =
          (∫ x in a..(a + n), φ x) + ∫ x in (a + n)..(a + n + 1), φ x := by
        have e : a + ((n + 1 : ℕ) : ℝ) = a + n + 1 := by push_cast; ring
        rw [e]
        have hI0 : IntervalIntegrable φ volume a (a + n) := by
          apply ContinuousOn.intervalIntegrable
          intro t ht
          rw [uIcc_of_le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])] at ht
          exact (hd t ht.1).continuousAt.continuousWithinAt
        rw [integral_add_adjacent_intervals hI0 (hint _ hp)]
      rw [hsplit, Finset.sum_range_succ]
      have hs := step n
      have hl := (cell_bounds hd hm hp).1
      have e6 : a + n + 1 / 2 = a + 1 / 2 + n := by ring
      rw [e6] at hl
      refine ⟨by linarith [ih.1], ?_⟩
      have := ih.2
      linarith
  obtain ⟨k1, k2⟩ := key n
  refine ⟨k1, ?_⟩
  have hn : φ (a + 1 / 2 + n) - φ (a + n) ≤ 0 := by
    have := (slope_bounds hd hm (x := a + n) (y := a + 1 / 2 + n)
      (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by linarith)).2
    have hneg' := hneg (a + 1 / 2 + n) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have e : (a + 1 / 2 + (n : ℝ)) - (a + n) = 1 / 2 := by ring
    rw [e] at this
    have h3 : (φ (a + 1 / 2 + n) - φ (a + n)) / (1 / 2) ≤ 0 := this.trans hneg'
    rw [div_le_iff₀ (by norm_num)] at h3
    linarith
  linarith

end Convex

/-- info: 'FormalResearch.Special.tail_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tail_midpoint

end FormalResearch.Special
