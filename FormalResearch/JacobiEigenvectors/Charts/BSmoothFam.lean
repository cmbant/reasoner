module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.PApproxFam

/-!
# Paper J, charts: Taylor expansions with an explicit smoothness bound, in `PAF` form

`BSB I N B g` is `BSmoothOn I N g` with the common bound `B` made explicit: `g, g', …, g^{(N)}` are bounded by `B`
on `I` and the first `N` iterated derivatives are differentiable on `I`.  Every `BSmoothOn` function satisfies `BSB`
for some `B` (`exists_bsb_of_bsmoothOn`), and the Taylor remainder is bounded by `B |t|^N` (`taylor_bsb`).

* `PAF.shift`: `h ↦ g_a(u_a + c h)` has a uniform polynomial expansion of order `N` for a family of functions with
  one common bound `B` (the uniform version of `BSmoothOn.papprox_shift_Icc`);
* `paf_dquot`: the difference quotient `(g_a(u_a + c₁ h) - g_a(u_a + c₂ h))/h`, extended by `(c₁ - c₂) g_a'(u_a)`
  at `h = 0`, has a uniform expansion of order `N - 1` when `g_a` is `BSB` of order `N`.
-/

@[expose] public section

noncomputable section

open Set Finset

namespace FormalResearch.JacobiEigenvectors.Charts

open FormalResearch.JacobiEigenvectors.Engine

/-- `BSmoothOn` with an explicit common bound. -/
def BSB (I : Set ℝ) (N : ℕ) (B : ℝ) (g : ℝ → ℝ) : Prop :=
  (∀ n < N, ∀ x ∈ I, DifferentiableAt ℝ (deriv^[n] g) x) ∧ ∀ n ≤ N, ∀ x ∈ I, |deriv^[n] g x| ≤ B

lemma BSB.mono {I : Set ℝ} {N M : ℕ} {B : ℝ} {g : ℝ → ℝ} (hMN : M ≤ N) (h : BSB I N B g) : BSB I M B g :=
  ⟨fun n hn => h.1 n (by omega), fun n hn => h.2 n (by omega)⟩

lemma BSB.deriv {I : Set ℝ} {N : ℕ} {B : ℝ} {g : ℝ → ℝ} (h : BSB I (N + 1) B g) :
    BSB I N B (deriv g) := by
  refine ⟨fun n hn x hx => ?_, fun n hn x hx => ?_⟩
  · have := h.1 (n + 1) (by omega) x hx
    rwa [Function.iterate_succ_apply] at this
  · have := h.2 (n + 1) (by omega) x hx
    rwa [Function.iterate_succ_apply] at this

lemma BSB.diff {I : Set ℝ} {N : ℕ} {B : ℝ} {g : ℝ → ℝ} (h : BSB I (N + 1) B g) :
    ∀ x ∈ I, DifferentiableAt ℝ g x := fun x hx => h.1 0 (by omega) x hx

lemma BSB.bdd {I : Set ℝ} {N : ℕ} {B : ℝ} {g : ℝ → ℝ} (h : BSB I N B g) : ∀ x ∈ I, |g x| ≤ B :=
  fun x hx => h.2 0 (by omega) x hx

/-- Every `BSmoothOn` function has an explicit common bound. -/
lemma exists_bsb_of_bsmoothOn : ∀ {I : Set ℝ} {N : ℕ} {g : ℝ → ℝ}, BSmoothOn I N g →
    ∃ B, 0 ≤ B ∧ BSB I N B g
  | I, 0, g, h => by
      obtain ⟨C, _, hC⟩ := BSmoothOn.iter_bdd h
      exact ⟨C, ‹_›, fun n hn => by omega, hC⟩
  | I, N + 1, g, h => by
      obtain ⟨B1, hB1, h1⟩ := exists_bsb_of_bsmoothOn h.d
      obtain ⟨C, hC0, hC⟩ := BSmoothOn.iter_bdd h
      refine ⟨max B1 C, le_max_of_le_left hB1, fun n hn x hx => ?_, fun n hn x hx => ?_⟩
      · rcases n with _ | n
        · exact h.diff x hx
        · rw [Function.iterate_succ_apply]
          exact h1.1 n (by omega) x hx
      · exact (hC n hn x hx).trans (le_max_right _ _)

/-- **Taylor's formula with the explicit constant `B`** (the quantitative form of `BSmoothOn.taylor_Icc`). -/
lemma taylor_bsb : ∀ {N : ℕ} {L R a' b' B : ℝ} (_hL : L < a') (_hR : b' < R) {g : ℝ → ℝ},
    0 ≤ B → BSB (Icc L R) N B g →
    ∀ u ∈ Icc a' b', ∀ t : ℝ, |t| ≤ min (a' - L) (R - b') → |g (u + t) - tay g N u t| ≤ B * |t| ^ N
  | 0, L, R, a', b', B, hL, hR, g, hB, hg => by
      intro u hu t ht
      have h1 : |t| ≤ a' - L := ht.trans (min_le_left _ _)
      have h2 : |t| ≤ R - b' := ht.trans (min_le_right _ _)
      have hus : u + t ∈ Icc L R :=
        ⟨by linarith [hu.1, (abs_le.mp h1).1], by linarith [hu.2, (abs_le.mp h2).2]⟩
      simpa [tay] using hg.bdd _ hus
  | N + 1, L, R, a', b', B, hL, hR, g, hB, hg => by
      intro u hu t ht
      have hC := taylor_bsb hL hR hB hg.deriv
      set ψ : ℝ → ℝ := fun s => g (u + s) - tay g (N + 1) u s with hψ
      have hus_mem : ∀ s, |s| ≤ |t| → u + s ∈ Icc L R := by
        intro s hs
        have hst := hs.trans ht
        have h1 : -(a' - L) ≤ s := (abs_le.mp (hst.trans (min_le_left _ _))).1
        have h2 : s ≤ R - b' := (abs_le.mp (hst.trans (min_le_right _ _))).2
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hψd : ∀ s, |s| ≤ |t| → HasDerivAt ψ (deriv g (u + s) - tay (deriv g) N u s) s := by
        intro s hs
        have h1 : HasDerivAt (fun s => g (u + s)) (deriv g (u + s)) s :=
          (hg.diff (u + s) (hus_mem s hs)).hasDerivAt.comp_const_add u s
        exact h1.sub (tay_hasDerivAt g N u s)
      have hbound : ∀ s ∈ Metric.closedBall (0 : ℝ) |t|, ‖deriv ψ s‖ ≤ B * |t| ^ N := by
        intro s hs
        have hs' : |s| ≤ |t| := by simpa [Metric.mem_closedBall, dist_zero_right] using hs
        rw [(hψd s hs').deriv, Real.norm_eq_abs]
        calc |deriv g (u + s) - tay (deriv g) N u s| ≤ B * |s| ^ N :=
              hC u hu s (hs'.trans ht)
          _ ≤ B * |t| ^ N := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hs' N) hB
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := ψ) (s := Metric.closedBall (0 : ℝ) |t|)
        (fun s hs => (hψd s (by simpa [Metric.mem_closedBall, dist_zero_right] using hs)).differentiableAt)
        hbound (convex_closedBall _ _)
        (Metric.mem_closedBall_self (abs_nonneg t))
        (show t ∈ Metric.closedBall (0 : ℝ) |t| by simp [Metric.mem_closedBall, dist_zero_right])
      have h0 : ψ 0 = 0 := by simp [hψ, tay, Finset.sum_range_succ', zero_pow]
      simp only [Real.norm_eq_abs, h0, sub_zero] at hmv
      calc |g (u + t) - tay g (N + 1) u t| = |ψ t| := rfl
        _ ≤ B * |t| ^ N * |t| := hmv
        _ = B * |t| ^ (N + 1) := by ring

variable {α : Type*} {S : Set α}

/-- **Uniform shift expansion.**  For a family `g a` with common bound `B` on `[L, R] ⊃ [a', b']` and base points
`U a ∈ [a', b']`, `h ↦ g a (U a + c h)` has a uniform polynomial expansion of order `N`. -/
theorem PAF.shift {L R a' b' B : ℝ} (hL : L < a') (hR : b' < R) (hB : 0 ≤ B) {N : ℕ} (g : α → ℝ → ℝ)
    (U : α → ℝ) (hg : ∀ a ∈ S, BSB (Icc L R) N B (g a)) (hU : ∀ a ∈ S, U a ∈ Icc a' b') (c : ℝ) :
    PAF S N (fun a h => g a (U a + c * h)) := by
  set δm := min (a' - L) (R - b') with hδm
  have hδm0 : 0 < δm := lt_min (by linarith) (by linarith)
  have hUL : ∀ a ∈ S, U a ∈ Icc L R := fun a ha =>
    ⟨by linarith [(hU a ha).1], by linarith [(hU a ha).2]⟩
  refine PAF.of_trunc N (fun n a => c ^ n * (deriv^[n] (g a) (U a) / (n.factorial : ℝ)))
    (C := (1 + |c|) ^ N * B) (fun n hn a ha => ?_) (B * |c| ^ N) (δm / (|c| + 1)) (by positivity)
    (fun a ha h hh => ?_)
  · have h1 := (hg a ha).2 n hn.le (U a) (hUL a ha)
    have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h2 : |deriv^[n] (g a) (U a) / (n.factorial : ℝ)| ≤ B := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < n.factorial)]
      calc |deriv^[n] (g a) (U a)| / n.factorial ≤ |deriv^[n] (g a) (U a)| / 1 :=
            div_le_div_of_nonneg_left (abs_nonneg _) one_pos hf
        _ ≤ B := by simpa using h1
    have h3 : |c| ^ n ≤ (1 + |c|) ^ N := by
      calc |c| ^ n ≤ (1 + |c|) ^ n := pow_le_pow_left₀ (abs_nonneg _) (by linarith) n
        _ ≤ (1 + |c|) ^ N := pow_le_pow_right₀ (by linarith [abs_nonneg c]) hn.le
    rw [abs_mul, abs_pow]
    exact mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
  · have hch : |c * h| ≤ δm := by
      rw [abs_mul]
      calc |c| * |h| ≤ (|c| + 1) * |h| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ ≤ (|c| + 1) * (δm / (|c| + 1)) := mul_le_mul_of_nonneg_left hh.le (by positivity)
        _ = δm := by field_simp
    have hT := taylor_bsb hL hR hB (hg a ha) (U a) (hU a ha) (c * h) hch
    have e : ∑ n ∈ range N, c ^ n * (deriv^[n] (g a) (U a) / (n.factorial : ℝ)) * h ^ n =
        tay (g a) N (U a) (c * h) := by
      simp only [tay]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_pow]; ring
    rw [e]
    calc |g a (U a + c * h) - tay (g a) N (U a) (c * h)| ≤ B * |c * h| ^ N := hT
      _ = B * |c| ^ N * |h| ^ N := by rw [abs_mul, mul_pow]; ring

/-- The difference quotient with the value `(c₁ - c₂) g'(u)` at `h = 0`. -/
def dquot (g : ℝ → ℝ) (u c₁ c₂ h : ℝ) : ℝ :=
  if h = 0 then (c₁ - c₂) * deriv g u else (g (u + c₁ * h) - g (u + c₂ * h)) / h

/-- **Uniform difference-quotient expansion** (order three, from `BSB` of order four). -/
theorem paf_dquot {L R a' b' B : ℝ} (hL : L < a') (hR : b' < R) (hB : 0 ≤ B) (g : α → ℝ → ℝ)
    (U : α → ℝ) (hg : ∀ a ∈ S, BSB (Icc L R) 4 B (g a)) (hU : ∀ a ∈ S, U a ∈ Icc a' b') (c₁ c₂ : ℝ) :
    PAF S 3 (fun a h => dquot (g a) (U a) c₁ c₂ h) := by
  set δm := min (a' - L) (R - b') with hδm
  have hδm0 : 0 < δm := lt_min (by linarith) (by linarith)
  have hUL : ∀ a ∈ S, U a ∈ Icc L R := fun a ha =>
    ⟨by linarith [(hU a ha).1], by linarith [(hU a ha).2]⟩
  set m := |c₁| + |c₂| + 1 with hm
  have hm0 : 1 ≤ m := by rw [hm]; linarith [abs_nonneg c₁, abs_nonneg c₂]
  refine PAF.of_three (fun a => deriv^[1] (g a) (U a) / (Nat.factorial 1 : ℝ) * (c₁ ^ 1 - c₂ ^ 1))
    (fun a => deriv^[2] (g a) (U a) / (Nat.factorial 2 : ℝ) * (c₁ ^ 2 - c₂ ^ 2))
    (fun a => deriv^[3] (g a) (U a) / (Nat.factorial 3 : ℝ) * (c₁ ^ 3 - c₂ ^ 3))
    (C := B * (m ^ 3 + m ^ 3)) (fun a ha => ?_) (B * (|c₁| ^ 4 + |c₂| ^ 4)) (δm / m) (by positivity)
    (fun a ha h hh => ?_)
  · have bd : ∀ n, 1 ≤ n → n ≤ 3 → |deriv^[n] (g a) (U a) / (Nat.factorial n : ℝ) * (c₁ ^ n - c₂ ^ n)| ≤
        B * (m ^ 3 + m ^ 3) := by
      intro n hn1 hn3
      have h1 := (hg a ha).2 n (by omega) (U a) (hUL a ha)
      have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
      have h2 : |deriv^[n] (g a) (U a) / (Nat.factorial n : ℝ)| ≤ B := by
        rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < n.factorial)]
        calc |deriv^[n] (g a) (U a)| / n.factorial ≤ |deriv^[n] (g a) (U a)| / 1 :=
              div_le_div_of_nonneg_left (abs_nonneg _) one_pos hf
          _ ≤ B := by simpa using h1
      have hc1 : |c₁| ^ n ≤ m ^ 3 :=
        (pow_le_pow_left₀ (abs_nonneg _) (by rw [hm]; linarith [abs_nonneg c₂]) n).trans
          (pow_le_pow_right₀ hm0 hn3)
      have hc2 : |c₂| ^ n ≤ m ^ 3 :=
        (pow_le_pow_left₀ (abs_nonneg _) (by rw [hm]; linarith [abs_nonneg c₁]) n).trans
          (pow_le_pow_right₀ hm0 hn3)
      have h4 : |c₁ ^ n - c₂ ^ n| ≤ m ^ 3 + m ^ 3 := by
        calc |c₁ ^ n - c₂ ^ n| ≤ |c₁ ^ n| + |c₂ ^ n| := abs_sub _ _
          _ ≤ _ := by rw [abs_pow, abs_pow]; exact add_le_add hc1 hc2
      rw [abs_mul]
      exact mul_le_mul h2 h4 (abs_nonneg _) hB
    exact ⟨bd 1 le_rfl (by norm_num), bd 2 (by norm_num) (by norm_num), bd 3 (by norm_num) le_rfl⟩
  · have hc1 : |c₁ * h| ≤ δm := by
      rw [abs_mul]
      calc |c₁| * |h| ≤ m * |h| := mul_le_mul_of_nonneg_right (by rw [hm]; linarith [abs_nonneg c₂]) (abs_nonneg _)
        _ ≤ m * (δm / m) := mul_le_mul_of_nonneg_left hh.le (by positivity)
        _ = δm := by field_simp
    have hc2 : |c₂ * h| ≤ δm := by
      rw [abs_mul]
      calc |c₂| * |h| ≤ m * |h| := mul_le_mul_of_nonneg_right (by rw [hm]; linarith [abs_nonneg c₁]) (abs_nonneg _)
        _ ≤ m * (δm / m) := mul_le_mul_of_nonneg_left hh.le (by positivity)
        _ = δm := by field_simp
    by_cases h0 : h = 0
    · subst h0
      simp [dquot]
      ring
    · have T1 := taylor_bsb hL hR hB (hg a ha) (U a) (hU a ha) (c₁ * h) hc1
      have T2 := taylor_bsb hL hR hB (hg a ha) (U a) (hU a ha) (c₂ * h) hc2
      have e : dquot (g a) (U a) c₁ c₂ h - (deriv^[1] (g a) (U a) / (Nat.factorial 1 : ℝ) * (c₁ ^ 1 - c₂ ^ 1) +
          h * (deriv^[2] (g a) (U a) / (Nat.factorial 2 : ℝ) * (c₁ ^ 2 - c₂ ^ 2)) +
          h ^ 2 * (deriv^[3] (g a) (U a) / (Nat.factorial 3 : ℝ) * (c₁ ^ 3 - c₂ ^ 3))) =
          ((g a (U a + c₁ * h) - tay (g a) 4 (U a) (c₁ * h)) -
            (g a (U a + c₂ * h) - tay (g a) 4 (U a) (c₂ * h))) / h := by
        simp only [dquot, h0, ite_false, tay, Finset.sum_range_succ, Finset.sum_range_zero]
        field_simp
        simp [Nat.factorial]
        ring
      rw [e, abs_div]
      have hh0 : 0 < |h| := abs_pos.mpr h0
      rw [div_le_iff₀ hh0]
      calc |(g a (U a + c₁ * h) - tay (g a) 4 (U a) (c₁ * h)) - (g a (U a + c₂ * h) - tay (g a) 4 (U a) (c₂ * h))|
          ≤ |g a (U a + c₁ * h) - tay (g a) 4 (U a) (c₁ * h)| + |g a (U a + c₂ * h) - tay (g a) 4 (U a) (c₂ * h)| :=
            abs_sub _ _
        _ ≤ B * |c₁ * h| ^ 4 + B * |c₂ * h| ^ 4 := add_le_add T1 T2
        _ = B * (|c₁| ^ 4 + |c₂| ^ 4) * |h| ^ 3 * |h| := by
            rw [abs_mul, abs_mul, mul_pow, mul_pow]; ring

end FormalResearch.JacobiEigenvectors.Charts
