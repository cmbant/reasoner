module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Far

/-!
# FIVE-U package E6, step S8 (N1): the squared-width series outside the hole

For a curve `s` with `ScaleHyp`, `TailHyp B` and `LowerHyp b a_min`, a point `x` in the cell `n` and `g_k = s'(k)²/(s_k - x)²`:
* near (`|k - n| ≤ n/2`, `|k - n| ≥ 1`): `g_k ≤ 4 e^{4C₀}/(k-n)²` (`g_near_right`, `g_near_left`; ratio bounds and
  `ScaleHyp.dist_right/left`);
* far (`k > 3n/2` or `k < n/2`): `g_k ≤ B²/(θ² k²)` (`g_far_right`, `g_far_left`; `growth_of_lower` separation).
Summing: `out_sum`: the cells `klow ≤ k ≤ n - j - 1` give `≤ K (1/j + 1/(klow - 1))`, the cells `k ≥ n + j + 1` give a summable
series with `∑' ≤ K (1/j + 1/n)`.  Since `e_k² ≤ B' s'(k)²` for the comb widths, this is the width-correction remainder
of `log_comb_decomp` outside the hole.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

lemma g_near_aux {a b d D E : ℝ} (hE : 1 ≤ E) (ha0 : 0 ≤ a) (hb : 0 < b) (hab : a ≤ E * b)
    (hD : 0 < D) (hd : D * b ≤ d) :
    a ^ 2 / d ^ 2 ≤ E ^ 2 / D ^ 2 := by
  have h1 : a ^ 2 ≤ (E * b) ^ 2 := pow_le_pow_left₀ ha0 hab 2
  have h2 : (D * b) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) hd 2
  calc a ^ 2 / d ^ 2 ≤ (E * b) ^ 2 / (D * b) ^ 2 :=
        div_le_div₀ (by positivity) h1 (by positivity) h2
    _ = E ^ 2 / D ^ 2 := by field_simp

lemma g_near_right {s s1 s2 s3 : ℝ → ℝ} {C0 n x m : ℝ} (hs : ScaleHyp s s1 s2 s3 C0) (hn : 2 ≤ n)
    (hm1 : 1 ≤ m) (hm : m ≤ n / 2) (hx2 : x ≤ s (n + 1 / 2)) :
    s1 (n + m) ^ 2 / (s (n + m) - x) ^ 2 ≤ 4 * Real.exp (4 * C0) / m ^ 2 := by
  have hr := (hs.s1_ratio hn (ξ := n + m) (by rw [abs_le]; constructor <;> linarith)).2
  have hd := hs.dist_right hn hm1 hm hx2
  have hn1 : 1 ≤ n := by linarith
  have hp := hs.pos n hn1
  have hp' := hs.pos (n + m) (by linarith)
  have hE : 1 ≤ Real.exp C0 := Real.one_le_exp hs.c0
  have hm0 : 0 < m := by linarith
  have hD : 0 < Real.exp (-C0) / 2 * m := by positivity
  have := g_near_aux hE hp'.le hp hr hD (by linarith : Real.exp (-C0) / 2 * m * s1 n ≤ s (n + m) - x)
  refine this.trans (le_of_eq ?_)
  have e1 : Real.exp (-C0) = (Real.exp C0)⁻¹ := Real.exp_neg C0
  have e2 : Real.exp (4 * C0) = Real.exp C0 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hE0 : 0 < Real.exp C0 := Real.exp_pos _
  rw [e1, e2]
  field_simp
  norm_num

lemma g_near_left {s s1 s2 s3 : ℝ → ℝ} {C0 n x m : ℝ} (hs : ScaleHyp s s1 s2 s3 C0) (hn : 2 ≤ n)
    (hm1 : 1 ≤ m) (hm : m ≤ n / 2) (hx1 : s (n - 1 / 2) ≤ x) :
    s1 (n - m) ^ 2 / (s (n - m) - x) ^ 2 ≤ 4 * Real.exp (4 * C0) / m ^ 2 := by
  have hr := (hs.s1_ratio hn (ξ := n - m) (by rw [abs_le]; constructor <;> linarith)).2
  have hd := hs.dist_left hn hm1 hm hx1
  have hn1 : 1 ≤ n := by linarith
  have hp := hs.pos n hn1
  have hp' := hs.pos (n - m) (by linarith)
  have hE : 1 ≤ Real.exp C0 := Real.one_le_exp hs.c0
  have hm0 : 0 < m := by linarith
  have hD : 0 < Real.exp (-C0) / 2 * m := by positivity
  have := g_near_aux hE hp'.le hp hr hD (by linarith : Real.exp (-C0) / 2 * m * s1 n ≤ -(s (n - m) - x))
  have e0 : (s (n - m) - x) ^ 2 = (-(s (n - m) - x)) ^ 2 := by ring
  rw [e0]
  rw [show -(s (n - m) - x) = x - s (n - m) by ring] at this ⊢
  refine this.trans (le_of_eq ?_)
  have e1 : Real.exp (-C0) = (Real.exp C0)⁻¹ := Real.exp_neg C0
  have e2 : Real.exp (4 * C0) = Real.exp C0 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hE0 : 0 < Real.exp C0 := Real.exp_pos _
  rw [e1, e2]
  field_simp
  norm_num

lemma g_far_aux {a u d B θ k : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ B * u / k) (hu : 0 < u) (hθ : 0 < θ)
    (hd : θ * u ≤ d) (hk : 0 < k) : a ^ 2 / d ^ 2 ≤ B ^ 2 / (θ ^ 2 * k ^ 2) := by
  have h1 : a ^ 2 ≤ (B * u / k) ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have h2 : (θ * u) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) hd 2
  calc a ^ 2 / d ^ 2 ≤ (B * u / k) ^ 2 / (θ * u) ^ 2 :=
        div_le_div₀ (by positivity) h1 (by positivity) h2
    _ = B ^ 2 / (θ ^ 2 * k ^ 2) := by field_simp

lemma g_far_right {s s1 s2 s3 : ℝ → ℝ} {C0 B b amin x n k : ℝ} (hs : ScaleHyp s s1 s2 s3 C0)
    (ht : TailHyp s s1 B) (hl : LowerHyp s s1 b amin) (hb : 0 < b) (ha : 1 ≤ amin) (hx : xiStar < x)
    (hn : 6 ≤ n) (hna : 2 * amin ≤ n) (hx2 : x ≤ s (n + 1 / 2)) (hk : 3 * n / 2 ≤ k) :
    s1 k ^ 2 / (s k - x) ^ 2 ≤ B ^ 2 / ((1 - 1 / (5 / 4 : ℝ) ^ b) ^ 2 * k ^ 2) := by
  have hk1 : 1 ≤ k := by linarith
  have hu := sub_pos.mpr (ht.gt k hk1)
  have h54 : (1 : ℝ) < (5 / 4 : ℝ) ^ b := Real.one_lt_rpow (by norm_num) hb
  have hg := growth_of_lower hs hl ha (amin := amin) (a := n + 1 / 2) (a' := k) (by linarith) (by linarith)
  have hr : (5 / 4 : ℝ) ≤ k / (n + 1 / 2) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith only [hk, hn]
  have h1 : (5 / 4 : ℝ) ^ b ≤ (k / (n + 1 / 2)) ^ b := Real.rpow_le_rpow (by norm_num) hr hb.le
  have hX : x - xiStar ≤ s (n + 1 / 2) - xiStar := by linarith
  have hXp : 0 ≤ x - xiStar := by linarith
  have hsep : (5 / 4 : ℝ) ^ b * (x - xiStar) ≤ s k - xiStar := by
    refine le_trans ?_ hg
    have hpos : 0 ≤ (k / (n + 1 / 2)) ^ b := Real.rpow_nonneg (by positivity) _
    calc (5 / 4 : ℝ) ^ b * (x - xiStar) ≤ (k / (n + 1 / 2)) ^ b * (x - xiStar) :=
          mul_le_mul_of_nonneg_right h1 hXp
      _ ≤ (k / (n + 1 / 2)) ^ b * (s (n + 1 / 2) - xiStar) := mul_le_mul_of_nonneg_left hX hpos
  have hθ : 0 < 1 - 1 / (5 / 4 : ℝ) ^ b := by
    have : 1 / (5 / 4 : ℝ) ^ b < 1 := by rw [div_lt_one (by linarith)]; exact h54
    linarith
  have hd : (1 - 1 / (5 / 4 : ℝ) ^ b) * (s k - xiStar) ≤ s k - x := by
    have h2 : x - xiStar ≤ 1 / (5 / 4 : ℝ) ^ b * (s k - xiStar) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]; linarith
    nlinarith only [h2]
  exact g_far_aux (by have := hs.pos k hk1; positivity) ((ht.up k hk1)) hu hθ hd (by linarith)

lemma g_far_left {s s1 s2 s3 : ℝ → ℝ} {C0 B b amin x n k : ℝ} (hs : ScaleHyp s s1 s2 s3 C0)
    (ht : TailHyp s s1 B) (hl : LowerHyp s s1 b amin) (hb : 0 < b) (ha : 1 ≤ amin)
    (hn : 6 ≤ n) (hx1 : s (n - 1 / 2) ≤ x) (hkm : amin ≤ k) (hk : k ≤ n / 2) :
    s1 k ^ 2 / (s k - x) ^ 2 ≤ B ^ 2 / (((4 / 3 : ℝ) ^ b - 1) ^ 2 * k ^ 2) := by
  have hk1 : 1 ≤ k := by linarith
  have hu := sub_pos.mpr (ht.gt k hk1)
  have h43 : (1 : ℝ) < (4 / 3 : ℝ) ^ b := Real.one_lt_rpow (by norm_num) hb
  have hg := growth_of_lower hs hl ha (amin := amin) (a := k) (a' := n - 1 / 2) hkm (by linarith)
  have hr : (4 / 3 : ℝ) ≤ (n - 1 / 2) / k := by
    rw [le_div_iff₀ (by linarith)]; nlinarith only [hk, hn]
  have h1 : (4 / 3 : ℝ) ^ b ≤ ((n - 1 / 2) / k) ^ b := Real.rpow_le_rpow (by norm_num) hr hb.le
  have hsep : (4 / 3 : ℝ) ^ b * (s k - xiStar) ≤ x - xiStar := by
    have := mul_le_mul_of_nonneg_right h1 hu.le
    linarith
  have hθ : 0 < (4 / 3 : ℝ) ^ b - 1 := by linarith
  have hd : ((4 / 3 : ℝ) ^ b - 1) * (s k - xiStar) ≤ -(s k - x) := by nlinarith only [hsep]
  have := g_far_aux (by have := hs.pos k hk1; positivity) ((ht.up k hk1)) hu hθ hd (by linarith)
  rwa [show (-(s k - x)) ^ 2 = (s k - x) ^ 2 by ring] at this

/-- Reflected tail of `1/m²`: `∑_{k = q-i}^{q-1} 1/(n-k)² ≤ 1/j - 1/(j+i)` for `n = q + j`. -/
lemma refl_sum_aux (q j : ℕ) (hq : 1 ≤ q) (hj : 1 ≤ j) : ∀ i : ℕ, i ≤ q →
    ∑ k ∈ Finset.Icc (q - i) (q - 1), 1 / (((q + j : ℕ) : ℝ) - k) ^ 2 ≤ 1 / (j : ℝ) - 1 / ((j : ℝ) + i) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  intro i
  induction i with
  | zero =>
    intro _
    have : Finset.Icc (q - 0) (q - 1) = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [this]; simp
  | succ i ih =>
    intro hi
    have e : Finset.Icc (q - (i + 1)) (q - 1) = insert (q - (i + 1)) (Finset.Icc (q - i) (q - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : q - (i + 1) ∉ Finset.Icc (q - i) (q - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [e, Finset.sum_insert hnot]
    have hk : (((q - (i + 1) : ℕ) : ℝ)) = (q : ℝ) - i - 1 := by
      rw [Nat.cast_sub hi, Nat.cast_add, Nat.cast_one]; ring
    have hn : (((q + j : ℕ) : ℝ) - ((q - (i + 1) : ℕ) : ℝ)) = (j : ℝ) + i + 1 := by
      rw [hk]; push_cast; ring
    rw [hn]
    have h1 := ih (by omega)
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have : 1 / ((j : ℝ) + i + 1) ^ 2 ≤ 1 / ((j : ℝ) + i) - 1 / ((j : ℝ) + ((i + 1 : ℕ) : ℝ)) := by
      push_cast
      rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma refl_sum (n j a : ℕ) (hj : 1 ≤ j) (hjn : j + 1 ≤ n) :
    ∑ k ∈ Finset.Icc a (n - j - 1), 1 / ((n : ℝ) - k) ^ 2 ≤ 1 / (j : ℝ) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  by_cases ha : a ≤ n - j - 1
  · have h := refl_sum_aux (n - j) j (by omega) hj (n - j - a) (by omega)
    have e1 : n - j - (n - j - a) = a := by omega
    have e2 : ((n - j) + j : ℕ) = n := by omega
    rw [e1, e2] at h
    have : 0 ≤ 1 / ((j : ℝ) + ((n - j - a : ℕ) : ℝ)) := by positivity
    linarith
  · have : Finset.Icc a (n - j - 1) = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [this]; simp only [Finset.sum_empty]; positivity

/-- The constant of `out_sum`. -/
noncomputable def outK (C0 B b : ℝ) : ℝ :=
  4 * Real.exp (4 * C0) + (B ^ 2 / ((1 - 1 / (5 / 4 : ℝ) ^ b) ^ 2) + B ^ 2 / (((4 / 3 : ℝ) ^ b - 1) ^ 2))

lemma outK_nonneg (C0 B b : ℝ) : 0 ≤ outK C0 B b := by unfold outK; positivity

/-- **N1.**  The squared-width series outside the hole (see the module docstring). -/
theorem out_sum {s s1 s2 s3 : ℝ → ℝ} {C0 B b amin x : ℝ} (hs : ScaleHyp s s1 s2 s3 C0) (ht : TailHyp s s1 B)
    (hl : LowerHyp s s1 b amin) (hb : 0 < b) (ha : 1 ≤ amin) (hx : xiStar < x) (n j : ℕ) (hn6 : 6 ≤ (n : ℝ))
    (hna : 2 * amin ≤ n) (hx1 : s ((n : ℝ) - 1 / 2) ≤ x) (hx2 : x ≤ s ((n : ℝ) + 1 / 2)) (hj : 1 ≤ j) :
    (∀ klow : ℕ, 2 ≤ klow → amin ≤ klow → j + 1 ≤ n →
        ∑ k ∈ Finset.Icc klow (n - j - 1), s1 (k : ℝ) ^ 2 / (s (k : ℝ) - x) ^ 2 ≤
          outK C0 B b * (1 / (j : ℝ) + 1 / ((klow : ℝ) - 1))) ∧
      Summable (fun m : ℕ => s1 ((n : ℝ) + j + 1 + m) ^ 2 / (s ((n : ℝ) + j + 1 + m) - x) ^ 2) ∧
      ∑' m : ℕ, s1 ((n : ℝ) + j + 1 + m) ^ 2 / (s ((n : ℝ) + j + 1 + m) - x) ^ 2 ≤
        outK C0 B b * (1 / (j : ℝ) + 1 / (n : ℝ)) := by
  have h54 : (1 : ℝ) < (5 / 4 : ℝ) ^ b := Real.one_lt_rpow (by norm_num) hb
  have h43 : (1 : ℝ) < (4 / 3 : ℝ) ^ b := Real.one_lt_rpow (by norm_num) hb
  set G1 : ℝ := 4 * Real.exp (4 * C0) with hG1
  set Gf : ℝ := B ^ 2 / ((1 - 1 / (5 / 4 : ℝ) ^ b) ^ 2) + B ^ 2 / (((4 / 3 : ℝ) ^ b - 1) ^ 2) with hGf
  have hG10 : 0 ≤ G1 := by positivity
  have hGf0 : 0 ≤ Gf := by positivity
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hn0 : (0 : ℝ) < n := by linarith
  have hn2 : (2 : ℝ) ≤ n := by linarith
  have hK : outK C0 B b = G1 + Gf := rfl
  rw [hK]
  refine ⟨?_, ?_⟩
  · intro klow hk2 hkam hjn
    have hk2r : (2 : ℝ) ≤ klow := by exact_mod_cast hk2
    have hpt : ∀ k ∈ Finset.Icc klow (n - j - 1),
        s1 (k : ℝ) ^ 2 / (s (k : ℝ) - x) ^ 2 ≤ G1 * (1 / ((n : ℝ) - k) ^ 2) + Gf * (1 / ((k : ℝ) ^ 2)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hkr : (k : ℝ) ≤ (n : ℝ) - j - 1 := by
        have : k + j + 1 ≤ n := by omega
        have : ((k + j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
        push_cast at this; linarith
      have hk2' : (2 : ℝ) ≤ k := le_trans hk2r (by exact_mod_cast hk.1)
      have hkam' : amin ≤ (k : ℝ) := le_trans hkam (by exact_mod_cast hk.1)
      have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
      by_cases hc : (n : ℝ) / 2 ≤ k
      · have := g_near_left (m := (n : ℝ) - k) hs hn2 (by linarith) (by linarith) hx1
        rw [sub_sub_cancel] at this
        refine this.trans ?_
        have e : G1 / ((n : ℝ) - k) ^ 2 = G1 * (1 / ((n : ℝ) - k) ^ 2) := by ring
        rw [hG1] at e ⊢
        have : 0 ≤ Gf * (1 / ((k : ℝ) ^ 2)) := by positivity
        rw [← hG1, e]; linarith
      · have hc' := not_le.mp hc
        have := g_far_left hs ht hl hb ha hn6 hx1 hkam' hc'.le
        refine this.trans ?_
        have e : B ^ 2 / (((4 / 3 : ℝ) ^ b - 1) ^ 2 * (k : ℝ) ^ 2) ≤ Gf * (1 / ((k : ℝ) ^ 2)) := by
          have e3 : B ^ 2 / (((4 / 3 : ℝ) ^ b - 1) ^ 2 * (k : ℝ) ^ 2) =
              B ^ 2 / ((4 / 3 : ℝ) ^ b - 1) ^ 2 * (1 / (k : ℝ) ^ 2) := by
            field_simp
          rw [e3, hGf]
          have h1 : 0 ≤ B ^ 2 / ((1 - 1 / (5 / 4 : ℝ) ^ b) ^ 2) * (1 / (k : ℝ) ^ 2) := by positivity
          nlinarith only [h1]
        have : 0 ≤ G1 * (1 / ((n : ℝ) - k) ^ 2) := by positivity
        linarith
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := refl_sum n j klow hj hjn
    have h2 := sum_Icc_inv_sq_le klow (n - j - 1) hk2
    have h3 : Gf * ∑ k ∈ Finset.Icc klow (n - j - 1), 1 / ((k : ℝ) ^ 2) ≤ Gf * (1 / ((klow : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left h2 hGf0
    have h4 : G1 * ∑ k ∈ Finset.Icc klow (n - j - 1), 1 / ((n : ℝ) - k) ^ 2 ≤ G1 * (1 / (j : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 hG10
    have hkm1 : 0 < (klow : ℝ) - 1 := by linarith
    have p1 : 0 ≤ 1 / (j : ℝ) := by positivity
    have p2 : 0 ≤ 1 / ((klow : ℝ) - 1) := by positivity
    nlinarith only [h3, h4, hG10, hGf0, p1, p2]
  · have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hpt : ∀ m : ℕ, s1 ((n : ℝ) + j + 1 + m) ^ 2 / (s ((n : ℝ) + j + 1 + m) - x) ^ 2 ≤
        G1 * (1 / (((j + 1 : ℕ) : ℝ) + m) ^ 2) + Gf * (1 / (((n + j + 1 : ℕ) : ℝ) + m) ^ 2) := by
      intro m
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have e1 : (((j + 1 : ℕ) : ℝ) + m) = (j : ℝ) + 1 + m := by push_cast; ring
      have e2 : (((n + j + 1 : ℕ) : ℝ) + m) = (n : ℝ) + j + 1 + m := by push_cast; ring
      rw [e1, e2]
      by_cases hc : (n : ℝ) + j + 1 + m ≤ 3 * n / 2
      · have := g_near_right (m := (j : ℝ) + 1 + m) hs hn2 (by linarith) (by linarith) hx2
        rw [show (n : ℝ) + ((j : ℝ) + 1 + m) = (n : ℝ) + j + 1 + m by ring] at this
        refine this.trans ?_
        have e : G1 / ((j : ℝ) + 1 + m) ^ 2 = G1 * (1 / ((j : ℝ) + 1 + m) ^ 2) := by ring
        have : 0 ≤ Gf * (1 / ((n : ℝ) + j + 1 + m) ^ 2) := by positivity
        rw [hG1] at e ⊢
        rw [← hG1, e]; linarith
      · have hc' := not_le.mp hc
        have := g_far_right hs ht hl hb ha hx hn6 hna hx2 hc'.le
        refine this.trans ?_
        have hk0 : (0 : ℝ) < ((n : ℝ) + j + 1 + m) ^ 2 := by positivity
        have e : B ^ 2 / ((1 - 1 / (5 / 4 : ℝ) ^ b) ^ 2 * ((n : ℝ) + j + 1 + m) ^ 2) ≤
            Gf * (1 / ((n : ℝ) + j + 1 + m) ^ 2) := by
          have hq : 0 < (1 - 1 / (5 / 4 : ℝ) ^ b) ^ 2 := by
            have : 1 / (5 / 4 : ℝ) ^ b < 1 := by rw [div_lt_one (by linarith)]; exact h54
            have : 0 < 1 - 1 / (5 / 4 : ℝ) ^ b := by linarith
            positivity
          have e3 : B ^ 2 / ((1 - 1 / (5 / 4 : ℝ) ^ b) ^ 2 * ((n : ℝ) + j + 1 + m) ^ 2) =
              B ^ 2 / (1 - 1 / (5 / 4 : ℝ) ^ b) ^ 2 * (1 / ((n : ℝ) + j + 1 + m) ^ 2) := by
            field_simp
          rw [e3, hGf]
          have h1 : 0 ≤ B ^ 2 / (((4 / 3 : ℝ) ^ b - 1) ^ 2) * (1 / ((n : ℝ) + j + 1 + m) ^ 2) := by positivity
          nlinarith only [h1]
        have : 0 ≤ G1 * (1 / ((j : ℝ) + 1 + m) ^ 2) := by positivity
        linarith
    have hnn : ∀ m : ℕ, 0 ≤ s1 ((n : ℝ) + j + 1 + m) ^ 2 / (s ((n : ℝ) + j + 1 + m) - x) ^ 2 :=
      fun m => by positivity
    have hsum : ∀ M : ℕ, ∑ m ∈ Finset.range M,
        s1 ((n : ℝ) + j + 1 + m) ^ 2 / (s ((n : ℝ) + j + 1 + m) - x) ^ 2 ≤
          G1 * (1 / (j : ℝ)) + Gf * (1 / (n : ℝ)) := by
      intro M
      refine (Finset.sum_le_sum (fun m _ => hpt m)).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h1 := sum_inv_sq_le (j + 1) (by omega) M
      have h2 := sum_inv_sq_le (n + j + 1) (by omega) M
      have e1 : (((j + 1 : ℕ) : ℝ) - 1) = j := by push_cast; ring
      have e2 : ((((n + j + 1 : ℕ) : ℝ)) - 1) = n + j := by push_cast; ring
      rw [e1] at h1
      rw [e2] at h2
      have h2' : 1 / ((n : ℝ) + j) ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn0 (by linarith)
      have a1 := mul_le_mul_of_nonneg_left h1 hG10
      have a2 := mul_le_mul_of_nonneg_left (h2.trans h2') hGf0
      linarith
    refine ⟨summable_of_sum_range_le hnn hsum, ?_⟩
    refine (Real.tsum_le_of_sum_range_le hnn hsum).trans ?_
    have p1 : 0 ≤ 1 / (j : ℝ) := by positivity
    have p2 : 0 ≤ 1 / (n : ℝ) := by positivity
    nlinarith only [hG10, hGf0, p1, p2]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.out_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms out_sum

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
