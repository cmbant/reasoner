module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Mid

/-!
# FIVE-U package E6, step S3 (far cells): midpoint remainders of `f_x ∘ s` for `|k - n| ≳ n/2`
(Lemma C12 (1), `cts:regII-fl`)

`UpperE6.mid_near` handles the cells `j < |k - n| ≤ L` with `L + 1/2 ≤ n/2`.  Here the cells beyond: `k > n + L` and
`k < n - L`.  Besides `ScaleHyp` the proof needs the *tip-relative growth* `TailHyp`: with `u(a) = s(a) - ξ_*`,
`s'(a) ≤ B u(a)/a` (`a ≥ 1`; for the taper `χ̃` this is `tilde_log_deriv`, `tailHyp_chiTilde`).

Write `X = x - ξ_*` and let `a_0` (right) resp. `a_1` (left) be the edge of the far zone.

* right: if `s(a_0) - ξ_* ≥ ρ X` with `ρ > 1` (`θ = 1 - 1/ρ`), then for `t ≥ a_0`: `s(t) - x ≥ θ u(t)`, `x + s(t) ≥ u(t)`,
  `s' ≤ B u/t`, hence `|g''(t)| ≤ K/t²` (`gSecond_far`, `K = 2 C_s B²/θ² + 2 C_0 B/θ`); the cell remainders are
  `≤ K/(6k²)`, summable, with `|∑_{k ≥ k_0} cellR k| ≤ K/(6(k_0 - 1))` (`far_right_sum`);
* left: if `s(a_1) - ξ_* ≤ (1 - θ) X`, then for `1 ≤ t ≤ a_1`: `x - s(t) ≥ θ X`, `x + s(t) ≥ X`, `s' ≤ B X/t` and
  the same bound holds (`far_left_sum`, the cells `k_0 ≤ k ≤ k_1`, `k_1 + 1/2 ≤ a_1`).

The separation hypotheses follow from a lower log-derivative bound `s' ≥ b u/a` (`u/a^b` nondecreasing; `sep_right`,
`sep_left`).  Class: proved.
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Holes

/-- Growth relative to the tip: `s > ξ_*` and `s'(a) ≤ B (s(a) - ξ_*)/a` on `[1, ∞)`. -/
structure TailHyp (s s1 : ℝ → ℝ) (B : ℝ) : Prop where
  gt : ∀ a, 1 ≤ a → xiStar < s a
  up : ∀ a, 1 ≤ a → s1 a ≤ B * (s a - xiStar) / a

/-- Lower log-derivative bound `s'(a) ≥ b (s(a) - ξ_*)/a` for `a ≥ a_min`. -/
structure LowerHyp (s s1 : ℝ → ℝ) (b amin : ℝ) : Prop where
  low : ∀ a, amin ≤ a → b * (s a - xiStar) / a ≤ s1 a

lemma fpp_bound2 : ∃ C : ℝ, 0 < C ∧ ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → y ≠ x →
    |realLogTSecond x y| ≤ C / |x - y| ^ 2 + C / (x + y) ^ 2 := by
  obtain ⟨C, hC, h1, _⟩ := combH_bounds
  refine ⟨C, hC, fun {x y} hx hy hxy => ?_⟩
  have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy.symm)
  have hs : 0 < x + y := by
    rcases hx.eq_or_lt with h | h
    · rcases hy.eq_or_lt with h' | h'
      · exact absurd (by rw [← h, ← h']) hxy
      · linarith
    · linarith
  have e1 := (h1 _ hd).2.2.2.2
  have e2 := (h1 _ hs).2.2.2.2
  unfold realLogTSecond
  exact (abs_add_le _ _).trans (add_le_add e1 e2)

lemma fp_bound2 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : y ≠ x) :
    |realLogTDeriv x y| ≤ 1 / |x - y| + 1 / (x + y) := by
  obtain ⟨_, _, h1, _⟩ := combH_bounds
  have hs : 0 < x + y := by
    rcases hx.eq_or_lt with h | h
    · rcases hy.eq_or_lt with h' | h'
      · exact absurd (by rw [← h, ← h']) hxy
      · linarith
    · linarith
  have p2 := h1 _ hs
  unfold realLogTDeriv
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have p1 := h1 _ (sub_pos.mpr hlt)
    simp only [hlt, ↓reduceIte]
    rw [abs_of_pos (sub_pos.mpr hlt)]
    have a1 := p1.1; have a2 := p2.1
    have b1 := p1.2.1; have b2 := p2.2.1
    rw [abs_le]; constructor <;> simp only [one_div] <;> linarith
  · have p1 := h1 _ (sub_pos.mpr hgt)
    simp only [not_lt.mpr hgt.le, ↓reduceIte]
    rw [abs_of_neg (sub_neg.mpr hgt), neg_sub]
    have a1 := p1.1; have a2 := p2.1
    have b1 := p1.2.1; have b2 := p2.2.1
    rw [abs_le]; constructor <;> simp only [one_div] <;> linarith

lemma far_alg {C θ B C0 w d z t σ σ2 fpp fp : ℝ} (hC : 0 < C) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hC0 : 0 ≤ C0)
    (hw : 0 < w) (ht : 0 < t) (hσ : 0 ≤ σ) (hσB : σ ≤ B * w / t) (hs2 : |σ2| ≤ C0 * σ / t) (hd : θ * w ≤ d)
    (hz : w ≤ z) (hfpp : |fpp| ≤ C / d ^ 2 + C / z ^ 2) (hfp : |fp| ≤ 1 / d + 1 / z) :
    |fpp * σ ^ 2 + fp * σ2| ≤ ((2 * C / θ ^ 2) * B ^ 2 + (2 / θ) * C0 * B) / t ^ 2 := by
  have hθw : 0 < θ * w := by positivity
  have hd0 : 0 < d := lt_of_lt_of_le hθw hd
  have hz0 : 0 < z := lt_of_lt_of_le hw hz
  have hzθ : θ * w ≤ z := by nlinarith only [hz, hθ1, hw]
  have f1 : C / d ^ 2 ≤ C / (θ * w) ^ 2 := by
    rw [div_eq_mul_one_div C, div_eq_mul_one_div C]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hθw.le hd 2)) hC.le
  have f2 : C / z ^ 2 ≤ C / (θ * w) ^ 2 := by
    rw [div_eq_mul_one_div C, div_eq_mul_one_div C]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hθw.le hzθ 2)) hC.le
  have g1 : 1 / d ≤ 1 / (θ * w) := one_div_le_one_div_of_le hθw hd
  have g2 : 1 / z ≤ 1 / (θ * w) := one_div_le_one_div_of_le hθw hzθ
  have hfpp' : |fpp| ≤ 2 * C / (θ * w) ^ 2 := by
    have : 2 * C / (θ * w) ^ 2 = C / (θ * w) ^ 2 + C / (θ * w) ^ 2 := by ring
    rw [this]; linarith
  have hfp' : |fp| ≤ 2 / (θ * w) := by
    have : 2 / (θ * w) = 1 / (θ * w) + 1 / (θ * w) := by ring
    rw [this]; linarith
  have hσ2 : σ ^ 2 ≤ (B * w / t) ^ 2 := pow_le_pow_left₀ hσ hσB 2
  have h1 : |fpp * σ ^ 2| ≤ (2 * C / θ ^ 2) * B ^ 2 / t ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg σ)]
    calc |fpp| * σ ^ 2 ≤ (2 * C / (θ * w) ^ 2) * (B * w / t) ^ 2 :=
          mul_le_mul hfpp' hσ2 (sq_nonneg _) (by positivity)
      _ = (2 * C / θ ^ 2) * B ^ 2 / t ^ 2 := by field_simp
  have hs2' : |σ2| ≤ C0 * B * w / t ^ 2 := by
    refine hs2.trans ?_
    calc C0 * σ / t ≤ C0 * (B * w / t) / t := by
          apply div_le_div_of_nonneg_right _ ht.le
          exact mul_le_mul_of_nonneg_left hσB hC0
      _ = C0 * B * w / t ^ 2 := by field_simp
  have h2 : |fp * σ2| ≤ (2 / θ) * C0 * B / t ^ 2 := by
    rw [abs_mul]
    calc |fp| * |σ2| ≤ (2 / (θ * w)) * (C0 * B * w / t ^ 2) :=
          mul_le_mul hfp' hs2' (abs_nonneg _) (by positivity)
      _ = (2 / θ) * C0 * B / t ^ 2 := by field_simp
  calc |fpp * σ ^ 2 + fp * σ2| ≤ |fpp * σ ^ 2| + |fp * σ2| := abs_add_le _ _
    _ ≤ _ := by
      have : ((2 * C / θ ^ 2) * B ^ 2 + (2 / θ) * C0 * B) / t ^ 2 =
          (2 * C / θ ^ 2) * B ^ 2 / t ^ 2 + (2 / θ) * C0 * B / t ^ 2 := by ring
      rw [this]; linarith

/-- Pointwise bound of `g''` in the far zone: if `s'(t) ≤ B w/t`, `|x - s(t)| ≥ θ w`, `x + s(t) ≥ w`, then
`|g''(t)| ≤ K/t²`. -/
lemma gSecond_far : ∃ Cs : ℝ, 0 < Cs ∧ ∀ {s s1 s2 s3 : ℝ → ℝ} {C0 B θ x t w : ℝ}, ScaleHyp s s1 s2 s3 C0 →
    0 < θ → θ ≤ 1 → xiStar ≤ x → 1 ≤ t → 0 ≤ s t → 0 < w → s1 t ≤ B * w / t → θ * w ≤ |x - s t| →
    w ≤ x + s t →
    |gSecond x s s1 s2 t| ≤ ((2 * Cs / θ ^ 2) * B ^ 2 + (2 / θ) * C0 * B) / t ^ 2 := by
  obtain ⟨Cs, hCs, hf⟩ := fpp_bound2
  refine ⟨Cs, hCs, fun {s s1 s2 s3 C0 B θ x t w} hs hθ hθ1 hx ht hs0 hw hs1 hd hz => ?_⟩
  have hx0 : 0 ≤ x := xiStar_pos.le.trans hx
  have hne : s t ≠ x := by
    intro h
    rw [h, sub_self, abs_zero] at hd
    nlinarith only [hd, hθ, hw]
  have hσ := hs.pos t ht
  have ht0 : 0 < t := by linarith
  have := far_alg (C := Cs) (θ := θ) (B := B) (C0 := C0) (w := w) (d := |x - s t|) (z := x + s t) (t := t)
    (σ := s1 t) (σ2 := s2 t) (fpp := realLogTSecond x (s t)) (fp := realLogTDeriv x (s t)) hCs hθ hθ1 hs.c0 hw
    ht0 hσ.le hs1 (by simpa using hs.b2 t ht) hd hz (hf hx0 hs0 hne) (fp_bound2 hx0 hs0 hne)
  unfold gSecond
  exact this

lemma scaleHyp_mono {s s1 s2 s3 : ℝ → ℝ} {C0 : ℝ} (h : ScaleHyp s s1 s2 s3 C0) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    s a ≤ s b := by
  have hm : MonotoneOn s (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · intro t ht; exact (h.d0 t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (h.d0 t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(h.d0 t (le_of_lt ht)).deriv]
      exact (h.pos t (le_of_lt ht)).le
  exact hm ha (ha.trans hab) hab

/-- A cell whose points satisfy `s ≥ 0`, `s ≠ x`, `|g''| ≤ K/t²` has remainder `≤ K/(6k²)` (`k ≥ 2`). -/
lemma cellR_far {s s1 s2 s3 : ℝ → ℝ} {C0 x k K : ℝ} (hs : ScaleHyp s s1 s2 s3 C0) (hx : 0 ≤ x) (hk : 2 ≤ k)
    (hc : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2), 0 ≤ s t ∧ s t ≠ x ∧ |gSecond x s s1 s2 t| ≤ K / t ^ 2) :
    |cellR x s k| ≤ K / (6 * k ^ 2) := by
  have hK : 0 ≤ K := by
    have h1 := (hc k ⟨by linarith, by linarith⟩).2.2
    have h2 : 0 ≤ K / k ^ 2 := le_trans (abs_nonneg _) h1
    by_contra hneg
    push Not at hneg
    have hk2 : 0 < k ^ 2 := by positivity
    exact absurd h2 (not_le.mpr (div_neg_of_neg_of_pos hneg hk2))
  have hB : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2), |gSecond x s s1 s2 t| ≤ 16 / 9 * K / k ^ 2 := by
    intro t ht
    refine ((hc t ht).2.2).trans ?_
    have h3 : 3 * k / 4 ≤ t := by linarith [ht.1]
    have hk0 : 0 < k := by linarith
    have : K / t ^ 2 ≤ K / (3 * k / 4) ^ 2 := by
      rw [div_eq_mul_one_div K, div_eq_mul_one_div K]
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h3 2)) hK
    refine this.trans (le_of_eq ?_)
    field_simp; ring
  have := cell_remainder hs hx (by linarith) (fun t ht => (hc t ht).1) (fun t ht => (hc t ht).2.1) hB
  unfold cellR
  refine this.trans ?_
  have hk2 : 0 < k ^ 2 := by positivity
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg hK hk2.le]

lemma sum_inv_sq_le (k0 : ℕ) (hk0 : 2 ≤ k0) (M : ℕ) :
    ∑ m ∈ Finset.range M, 1 / (((k0 : ℝ) + m) ^ 2) ≤ 1 / ((k0 : ℝ) - 1) := by
  have hk : (1 : ℝ) < k0 := by exact_mod_cast hk0
  induction M with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact one_div_nonneg.mpr (by linarith)
  | succ M ih =>
    have key : ∀ M : ℕ, ∑ m ∈ Finset.range M, 1 / (((k0 : ℝ) + m) ^ 2) ≤
        1 / ((k0 : ℝ) - 1) - 1 / ((k0 : ℝ) + M - 1) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih2 =>
        rw [Finset.sum_range_succ]
        have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
        have h1 : 0 < (k0 : ℝ) + M - 1 := by linarith
        have : 1 / (((k0 : ℝ) + M) ^ 2) ≤ 1 / ((k0 : ℝ) + M - 1) - 1 / ((k0 : ℝ) + ((M + 1 : ℕ) : ℝ) - 1) := by
          push_cast
          rw [div_sub_div _ _ h1.ne' (by linarith), div_le_div_iff₀ (by positivity) (by nlinarith)]
          nlinarith
        linarith
    have := key (M + 1)
    have hp : 0 < 1 / ((k0 : ℝ) + ((M + 1 : ℕ) : ℝ) - 1) := by
      have : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      apply one_div_pos.mpr; linarith
    linarith

/-- The cells to the right of `a_0`: summable, total `≤ K/(6 (k_0 - 1))` with `K = 2 C_s B²/θ² + 2 C_0 B/θ`,
`θ = 1 - 1/ρ`, `C_s` absolute. -/
theorem far_right_sum : ∃ Cs : ℝ, 0 < Cs ∧ ∀ {s s1 s2 s3 : ℝ → ℝ} {C0 B ρ x a0 : ℝ}, ScaleHyp s s1 s2 s3 C0 →
    TailHyp s s1 B → 1 < ρ → xiStar ≤ x → 1 ≤ a0 → ρ * (x - xiStar) ≤ s a0 - xiStar → ∀ k0 : ℕ, 2 ≤ k0 →
    a0 + 1 / 2 ≤ k0 →
    Summable (fun m : ℕ => cellR x s ((k0 : ℝ) + m)) ∧
      |∑' m : ℕ, cellR x s ((k0 : ℝ) + m)| ≤
        ((2 * Cs / (1 - 1 / ρ) ^ 2) * B ^ 2 + (2 / (1 - 1 / ρ)) * C0 * B) / (6 * ((k0 : ℝ) - 1)) := by
  obtain ⟨Cs, hCs, hg⟩ := gSecond_far
  refine ⟨Cs, hCs, fun {s s1 s2 s3 C0 B ρ x a0} hs ht hρ hx ha0 hsep k0 hk0 hka => ?_⟩
  have hxi := xiStar_pos
  have hx0 : 0 ≤ x := hxi.le.trans hx
  have hB : 0 ≤ B := by
    have h1 := hs.pos 1 le_rfl
    have h2 := ht.up 1 le_rfl
    have h3 := ht.gt 1 le_rfl
    by_contra hneg
    push Not at hneg
    have : B * (s 1 - xiStar) / 1 < 0 := by
      rw [div_one]; exact mul_neg_of_neg_of_pos hneg (by linarith)
    linarith
  set θ : ℝ := 1 - 1 / ρ with hθ
  have hρ0 : 0 < ρ := by linarith
  have hθ0 : 0 < θ := by rw [hθ]; have : 1 / ρ < 1 := (div_lt_one hρ0).mpr hρ; linarith
  have hθ1 : θ ≤ 1 := by rw [hθ]; have : 0 < 1 / ρ := by positivity
                         linarith
  set K : ℝ := ((2 * Cs / θ ^ 2) * B ^ 2 + (2 / θ) * C0 * B) with hKdef
  have hK0 : 0 ≤ K := by
    have := hs.c0
    rw [hKdef]; positivity
  have hcell : ∀ m : ℕ, |cellR x s ((k0 : ℝ) + m)| ≤ K / 6 * (1 / (((k0 : ℝ) + m) ^ 2)) := by
    intro m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hk2 : (2 : ℝ) ≤ (k0 : ℝ) + m := by
      have : (2 : ℝ) ≤ k0 := by exact_mod_cast hk0
      linarith
    have hc : ∀ t ∈ Icc (((k0 : ℝ) + m) - 1 / 2) (((k0 : ℝ) + m) + 1 / 2),
        0 ≤ s t ∧ s t ≠ x ∧ |gSecond x s s1 s2 t| ≤ K / t ^ 2 := by
      intro t htm
      have hta : a0 ≤ t := by linarith [htm.1]
      have ht1 : 1 ≤ t := ha0.trans hta
      have hmono := scaleHyp_mono hs ha0 hta
      have hgt := ht.gt t ht1
      have hs0 : 0 ≤ s t := by linarith
      set w : ℝ := s t - xiStar with hw
      have hw0 : 0 < w := by rw [hw]; linarith
      have hX : x - xiStar ≤ w / ρ := by
        rw [le_div_iff₀ hρ0]; nlinarith only [hsep, hmono, hw]
      have hdw : θ * w ≤ |x - s t| := by
        rw [abs_sub_comm, abs_of_nonneg (by
          have : w / ρ ≤ w := div_le_self hw0.le hρ.le
          linarith)]
        have : θ * w = w - w / ρ := by rw [hθ]; field_simp
        linarith
      have hne : s t ≠ x := by
        intro h; rw [h, sub_self, abs_zero] at hdw; nlinarith only [hdw, hθ0, hw0]
      refine ⟨hs0, hne, ?_⟩
      exact hg hs hθ0 hθ1 hx ht1 hs0 hw0 (by simpa [hw] using ht.up t ht1) hdw (by
        rw [hw]; linarith)
    have := cellR_far hs hx0 hk2 hc
    refine this.trans (le_of_eq ?_)
    field_simp
  have hsum : Summable (fun m : ℕ => K / 6 * (1 / (((k0 : ℝ) + m) ^ 2))) := by
    have h1 : Summable (fun m : ℕ => 1 / (((m + 1 : ℕ) : ℝ) ^ 2)) := by
      have := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      exact (summable_nat_add_iff 1).mpr this
    refine (h1.mul_left (K / 6)).of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
    have hk1 : (1 : ℝ) ≤ k0 := by exact_mod_cast (by omega : 1 ≤ k0)
    have : (((m + 1 : ℕ) : ℝ)) ≤ (k0 : ℝ) + m := by push_cast; linarith
    have h2 : 1 / (((k0 : ℝ) + m) ^ 2) ≤ 1 / (((m + 1 : ℕ) : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) this 2)
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hsm : Summable (fun m : ℕ => cellR x s ((k0 : ℝ) + m)) :=
    Summable.of_norm_bounded hsum (fun m => by rw [Real.norm_eq_abs]; exact hcell m)
  refine ⟨hsm, ?_⟩
  have hk1 : (1 : ℝ) < k0 := by exact_mod_cast (by omega : 1 < k0)
  calc |∑' m : ℕ, cellR x s ((k0 : ℝ) + m)| = ‖∑' m : ℕ, cellR x s ((k0 : ℝ) + m)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' m : ℕ, K / 6 * (1 / (((k0 : ℝ) + m) ^ 2)) :=
        tsum_of_norm_bounded hsum.hasSum (fun m => by rw [Real.norm_eq_abs]; exact hcell m)
    _ ≤ K / 6 * (1 / ((k0 : ℝ) - 1)) := by
        rw [tsum_mul_left]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (Real.tsum_le_of_sum_range_le (fun m => by positivity) (fun M => sum_inv_sq_le k0 hk0 M))
    _ = K / (6 * ((k0 : ℝ) - 1)) := by field_simp

lemma sum_Icc_inv_sq_le (k0 k1 : ℕ) (hk0 : 2 ≤ k0) :
    ∑ k ∈ Finset.Icc k0 k1, 1 / ((k : ℝ) ^ 2) ≤ 1 / ((k0 : ℝ) - 1) := by
  have e : Finset.Icc k0 k1 = Finset.Ico k0 (k1 + 1) := by ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [e, Finset.sum_Ico_eq_sum_range]
  have := sum_inv_sq_le k0 hk0 (k1 + 1 - k0)
  refine le_trans (le_of_eq ?_) this
  refine Finset.sum_congr rfl fun m _ => ?_
  push_cast; rfl

/-- The cells to the left of `a_1` (and `≥ 3/2`): `|∑_{k_0 ≤ k ≤ k_1} cellR k| ≤ K/(6 (k_0 - 1))`,
`K = 2 C_s B²/θ² + 2 C_0 B/θ`. -/
theorem far_left_sum : ∃ Cs : ℝ, 0 < Cs ∧ ∀ {s s1 s2 s3 : ℝ → ℝ} {C0 B θ x a1 : ℝ}, ScaleHyp s s1 s2 s3 C0 →
    TailHyp s s1 B → 0 < θ → θ ≤ 1 → xiStar < x → s a1 - xiStar ≤ (1 - θ) * (x - xiStar) → ∀ k0 k1 : ℕ,
    2 ≤ k0 → (k1 : ℝ) + 1 / 2 ≤ a1 →
    |∑ k ∈ Finset.Icc k0 k1, cellR x s (k : ℝ)| ≤
      ((2 * Cs / θ ^ 2) * B ^ 2 + (2 / θ) * C0 * B) / (6 * ((k0 : ℝ) - 1)) := by
  obtain ⟨Cs, hCs, hg⟩ := gSecond_far
  refine ⟨Cs, hCs, fun {s s1 s2 s3 C0 B θ x a1} hs ht hθ0 hθ1 hx hsep k0 k1 hk0 hk1 => ?_⟩
  have hxi := xiStar_pos
  have hx0 : 0 ≤ x := by linarith
  have hB : 0 ≤ B := by
    have h1 := hs.pos 1 le_rfl
    have h2 := ht.up 1 le_rfl
    have h3 := ht.gt 1 le_rfl
    by_contra hneg
    push Not at hneg
    have : B * (s 1 - xiStar) / 1 < 0 := by
      rw [div_one]; exact mul_neg_of_neg_of_pos hneg (by linarith)
    linarith
  set K : ℝ := ((2 * Cs / θ ^ 2) * B ^ 2 + (2 / θ) * C0 * B) with hKdef
  have hK0 : 0 ≤ K := by
    have := hs.c0
    rw [hKdef]; positivity
  set X : ℝ := x - xiStar with hXdef
  have hX0 : 0 < X := by rw [hXdef]; linarith
  have hcell : ∀ k ∈ Finset.Icc k0 k1, |cellR x s (k : ℝ)| ≤ K / 6 * (1 / ((k : ℝ) ^ 2)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk0.trans hk.1
    have hkk : (k : ℝ) ≤ k1 := by exact_mod_cast hk.2
    have hc : ∀ t ∈ Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2),
        0 ≤ s t ∧ s t ≠ x ∧ |gSecond x s s1 s2 t| ≤ K / t ^ 2 := by
      intro t htm
      have ht1 : 1 ≤ t := by linarith [htm.1]
      have hta : t ≤ a1 := by linarith [htm.2]
      have hmono := scaleHyp_mono hs ht1 hta
      have hgt := ht.gt t ht1
      have hs0 : 0 ≤ s t := by linarith
      have hu : s t - xiStar ≤ (1 - θ) * X := by rw [hXdef]; linarith
      have hdX : θ * X ≤ x - s t := by rw [hXdef] at hu ⊢; nlinarith only [hu]
      have hdpos : 0 < x - s t := lt_of_lt_of_le (by positivity) hdX
      have hdw : θ * X ≤ |x - s t| := by rw [abs_of_pos hdpos]; exact hdX
      have hne : s t ≠ x := by intro h; rw [h, sub_self] at hdpos; exact lt_irrefl _ hdpos
      refine ⟨hs0, hne, ?_⟩
      have huX : s t - xiStar ≤ X := by nlinarith only [hu, hθ0, hX0]
      have hs1 : s1 t ≤ B * X / t := by
        refine (ht.up t ht1).trans ?_
        apply div_le_div_of_nonneg_right _ (by linarith)
        exact mul_le_mul_of_nonneg_left huX hB
      exact hg hs hθ0 hθ1 hx.le ht1 hs0 hX0 hs1 hdw (by rw [hXdef]; linarith)
    have := cellR_far hs hx0 hk2 hc
    refine this.trans (le_of_eq ?_)
    field_simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hcell).trans ?_)
  rw [← Finset.mul_sum]
  have := sum_Icc_inv_sq_le k0 k1 hk0
  have hk1' : (1 : ℝ) < k0 := by exact_mod_cast (by omega : 1 < k0)
  calc K / 6 * ∑ k ∈ Finset.Icc k0 k1, 1 / ((k : ℝ) ^ 2) ≤ K / 6 * (1 / ((k0 : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = K / (6 * ((k0 : ℝ) - 1)) := by field_simp

/-- `u/a^b` is nondecreasing on `[a_min, ∞)` when `s' ≥ b u/a` (`u = s - ξ_*`). -/
lemma mono_ratio {s s1 s2 s3 : ℝ → ℝ} {C0 b amin : ℝ} (hs : ScaleHyp s s1 s2 s3 C0) (hl : LowerHyp s s1 b amin)
    (ha : 1 ≤ amin) :
    MonotoneOn (fun a => (s a - xiStar) * a ^ (-b)) (Ici amin) := by
  have hd : ∀ a, amin ≤ a → HasDerivAt (fun a => (s a - xiStar) * a ^ (-b))
      (s1 a * a ^ (-b) + (s a - xiStar) * (-b * a ^ (-b - 1))) a := by
    intro a h
    exact ((hs.d0 a (ha.trans h)).sub_const xiStar).mul (Real.hasDerivAt_rpow_const (Or.inl (by linarith)))
  refine monotoneOn_of_deriv_nonneg (convex_Ici amin) ?_ ?_ ?_
  · intro a h; exact (hd a h).continuousAt.continuousWithinAt
  · intro a h
    rw [interior_Ici] at h
    exact (hd a (le_of_lt h)).differentiableAt.differentiableWithinAt
  · intro a h
    rw [interior_Ici] at h
    have ha0 : 0 < a := by linarith [h.out]
    have hh : amin ≤ a := le_of_lt h
    rw [(hd a hh).deriv]
    have h2 : a ^ (-b - 1) = a ^ (-b) / a := by rw [Real.rpow_sub_one ha0.ne']
    have hp : 0 < a ^ (-b) := Real.rpow_pos_of_pos ha0 _
    have h1 := hl.low a hh
    rw [h2]
    have : b * (s a - xiStar) / a * a ^ (-b) ≤ s1 a * a ^ (-b) := mul_le_mul_of_nonneg_right h1 hp.le
    have e : (s a - xiStar) * (-b * (a ^ (-b) / a)) = -(b * (s a - xiStar) / a * a ^ (-b)) := by ring
    rw [e]; linarith

/-- Growth of `u = s - ξ_*` from the lower log-derivative bound: for `amin ≤ a ≤ a'`,
`(a'/a)^b u(a) ≤ u(a')`. -/
lemma growth_of_lower {s s1 s2 s3 : ℝ → ℝ} {C0 b amin a a' : ℝ} (hs : ScaleHyp s s1 s2 s3 C0)
    (hl : LowerHyp s s1 b amin) (ha : 1 ≤ amin) (h1 : amin ≤ a) (h2 : a ≤ a') :
    (a' / a) ^ b * (s a - xiStar) ≤ s a' - xiStar := by
  have hm := mono_ratio hs hl ha h1 (h1.trans h2) h2
  simp only at hm
  have ha0 : 0 < a := by linarith
  have ha'0 : 0 < a' := by linarith
  have e1 : (a' / a) ^ b = a' ^ b * a ^ (-b) := by
    rw [Real.div_rpow ha'0.le ha0.le, Real.rpow_neg ha0.le, div_eq_mul_inv]
  have hp : 0 < a' ^ b := Real.rpow_pos_of_pos ha'0 _
  have e2 : a' ^ (-b) * a' ^ b = 1 := by rw [← Real.rpow_add ha'0]; simp
  have hm' : (s a - xiStar) * a ^ (-b) * a' ^ b ≤ (s a' - xiStar) * a' ^ (-b) * a' ^ b :=
    mul_le_mul_of_nonneg_right hm hp.le
  rw [e1]
  calc a' ^ b * a ^ (-b) * (s a - xiStar) = (s a - xiStar) * a ^ (-b) * a' ^ b := by ring
    _ ≤ (s a' - xiStar) * a' ^ (-b) * a' ^ b := hm'
    _ = s a' - xiStar := by rw [mul_assoc, e2, mul_one]

/-- **S3, the far cells.**  For `x` in the cell `n` (`6 ≤ n`, `2 a_min ≤ n`), `L = (n-1)/2` (so `L + 1/2 ≤ n/2`), a
curve `s` with `ScaleHyp`, `TailHyp B` and the two-sided log-derivative control `b u/a ≤ s' ≤ B u/a` (`LowerHyp b a_min`):
* the cells `k ≥ n + L + 1` give a summable series with `|∑ cellR| ≤ K_R/(6 (n + L))`;
* the cells `k_0 ≤ k ≤ n - L - 1` give `|∑ cellR| ≤ K_L/(6 (k_0 - 1))`,
`K_R = 2C_s B²/θ_R² + 2 C_0 B/θ_R`, `θ_R = 1 - (5/4)^{-b}`, `K_L = 2 C_s B²/θ_L² + 2 C_0 B/θ_L`, `θ_L = 1 - (3/4)^b`. -/
theorem s3_far : ∃ Cr Cl : ℝ, 0 < Cr ∧ 0 < Cl ∧ ∀ {s s1 s2 s3 : ℝ → ℝ} {C0 B b amin x : ℝ}, ScaleHyp s s1 s2 s3 C0 →
    TailHyp s s1 B → LowerHyp s s1 b amin → 0 < b → 1 ≤ amin → xiStar < x → ∀ n : ℕ, 6 ≤ n → 2 * amin ≤ n →
    s ((n : ℝ) - 1 / 2) ≤ x → x ≤ s ((n : ℝ) + 1 / 2) →
    (Summable (fun m : ℕ => cellR x s (((n + (n - 1) / 2 + 1 : ℕ) : ℝ) + m)) ∧
      |∑' m : ℕ, cellR x s (((n + (n - 1) / 2 + 1 : ℕ) : ℝ) + m)| ≤
        ((2 * Cr / (1 - 1 / (5 / 4 : ℝ) ^ b) ^ 2) * B ^ 2 + (2 / (1 - 1 / (5 / 4 : ℝ) ^ b)) * C0 * B) /
          (6 * (((n + (n - 1) / 2 + 1 : ℕ) : ℝ) - 1))) ∧
    ∀ k0 : ℕ, 2 ≤ k0 →
      |∑ k ∈ Finset.Icc k0 (n - (n - 1) / 2 - 1), cellR x s (k : ℝ)| ≤
        ((2 * Cl / (1 - (3 / 4 : ℝ) ^ b) ^ 2) * B ^ 2 + (2 / (1 - (3 / 4 : ℝ) ^ b)) * C0 * B) /
          (6 * ((k0 : ℝ) - 1)) := by
  obtain ⟨Cr, hCr, hR⟩ := far_right_sum
  obtain ⟨Cl, hCl, hL⟩ := far_left_sum
  refine ⟨Cr, Cl, hCr, hCl, fun {s s1 s2 s3 C0 B b amin x} hs ht hl hb ha hx n hn hna hx1 hx2 => ?_⟩
  have hxi := xiStar_pos
  set L : ℕ := (n - 1) / 2 with hLdef
  have hL1 : 2 * L + 1 ≤ n := by omega
  have hL2 : n ≤ 2 * L + 2 := by omega
  have hL1r : 2 * (L : ℝ) + 1 ≤ n := by exact_mod_cast hL1
  have hL2r : (n : ℝ) ≤ 2 * L + 2 := by exact_mod_cast hL2
  have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  constructor
  · set a0 : ℝ := (n : ℝ) + L + 1 / 2 with ha0
    set a' : ℝ := (n : ℝ) + 1 / 2 with ha'
    have h54 : (1 : ℝ) < (5 / 4 : ℝ) ^ b := Real.one_lt_rpow (by norm_num) hb
    have hr : (5 / 4 : ℝ) ≤ a0 / a' := by
      rw [le_div_iff₀ (by rw [ha']; linarith)]; rw [ha0, ha']; nlinarith only [hL2r, hn6]
    have hg := growth_of_lower hs hl ha (amin := amin) (a := a') (a' := a0) (by rw [ha']; linarith)
      (by rw [ha0, ha']; linarith)
    have h1 : (5 / 4 : ℝ) ^ b ≤ (a0 / a') ^ b := Real.rpow_le_rpow (by norm_num) hr hb.le
    have hX : x - xiStar ≤ s a' - xiStar := by linarith
    have hsep : (5 / 4 : ℝ) ^ b * (x - xiStar) ≤ s a0 - xiStar := by
      refine le_trans ?_ hg
      have hXp : 0 ≤ x - xiStar := by linarith
      have hpos : 0 ≤ (a0 / a') ^ b := Real.rpow_nonneg (by rw [ha0, ha']; positivity) _
      calc (5 / 4 : ℝ) ^ b * (x - xiStar) ≤ (a0 / a') ^ b * (x - xiStar) := mul_le_mul_of_nonneg_right h1 hXp
        _ ≤ (a0 / a') ^ b * (s a' - xiStar) := mul_le_mul_of_nonneg_left hX hpos
    have := hR hs ht h54 hx.le (by rw [ha0]; linarith) hsep (n + L + 1) (by omega) (by rw [ha0]; push_cast; linarith)
    exact this
  · intro k0 hk0
    set a1 : ℝ := (n : ℝ) - L - 1 / 2 with ha1
    set a'' : ℝ := (n : ℝ) - 1 / 2 with ha''
    have h34 : (3 / 4 : ℝ) ^ b < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hb
    have h34p : 0 < (3 / 4 : ℝ) ^ b := Real.rpow_pos_of_pos (by norm_num) _
    have hamin : amin ≤ a1 := by rw [ha1]; linarith
    have hr : (4 / 3 : ℝ) ≤ a'' / a1 := by
      rw [le_div_iff₀ (by rw [ha1]; linarith)]; rw [ha1, ha'']; nlinarith only [hL2r, hn6]
    have hg := growth_of_lower hs hl ha (amin := amin) (a := a1) (a' := a'') hamin (by rw [ha1, ha'']; linarith)
    have h1 : (4 / 3 : ℝ) ^ b ≤ (a'' / a1) ^ b := Real.rpow_le_rpow (by norm_num) hr hb.le
    have hu1 : 0 ≤ s a1 - xiStar := by
      have := ht.gt a1 (by rw [ha1]; linarith); linarith
    have hX : s a'' - xiStar ≤ x - xiStar := by linarith
    have hprod : (3 / 4 : ℝ) ^ b * (4 / 3 : ℝ) ^ b = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have hsep : s a1 - xiStar ≤ (1 - (1 - (3 / 4 : ℝ) ^ b)) * (x - xiStar) := by
      have e : (1 - (1 - (3 / 4 : ℝ) ^ b)) = (3 / 4 : ℝ) ^ b := by ring
      rw [e]
      have h2 : (4 / 3 : ℝ) ^ b * (s a1 - xiStar) ≤ x - xiStar := by
        refine le_trans ?_ (hg.trans hX)
        exact mul_le_mul_of_nonneg_right h1 hu1
      calc s a1 - xiStar = (3 / 4 : ℝ) ^ b * ((4 / 3 : ℝ) ^ b * (s a1 - xiStar)) := by
            rw [← mul_assoc, hprod, one_mul]
        _ ≤ (3 / 4 : ℝ) ^ b * (x - xiStar) := mul_le_mul_of_nonneg_left h2 h34p.le
    have hk1 : ((n - L - 1 : ℕ) : ℝ) = (n : ℝ) - L - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    have := hL hs ht (θ := 1 - (3 / 4 : ℝ) ^ b) (by linarith) (by linarith) hx hsep k0 (n - L - 1) hk0
      (by rw [hk1, ha1]; linarith)
    exact this

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.s3_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms s3_far

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
