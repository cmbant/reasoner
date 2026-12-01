module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Arc
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Sums
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Dist

/-!
# FIVE-U package E8, part 21: the Airy product tail on the good circle (pointwise bound)

`CircHyp`: the data of the circle estimate (a good radius `R` in the cell `N`, sites `us`, widths `es` with
`|a_k - u_k| ≤ K_d λ k^{-2/3}`, `ε_k² ≤ K_e λ`, `λ ≤ K_l N^{-2/3}`).  For `u = R e^{iθ}`, `θ ∈ [0, 2π]`:

* `factor_bound`: `‖factor_k(u) - 1‖ ≤ t_k(θ)` (`k ≤ 2N`; first-order term `2 K_d λ k^{-2/3}/A_k` and second-order term
  `E_1 λ/(A_k² + β_k²(θ-π)²)`, `A_k = |R - |a_k||`, `β_k = (5/π) N^{1/3} k^{1/3}`) or `≤ M_t λ k^{-4/3}` (`k > 2N`);
* `tail_sub_one_le`: `‖T(u) - 1‖ ≤ exp(S_b(θ)) - 1`, `S_b = ∑_{k=2}^{2N} t_k + 3 M_t λ N^{-1/3}`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.Upper.Window FormalResearch.Special

/-- Data of the circle estimate. -/
structure CircHyp (N : ℕ) (R : ℝ) (us es : ℕ → ℝ) (Kd Ke Kl lam : ℝ) : Prop where
  hN : 10 ≤ N
  h1 : |airyZero N| < R
  h2 : R < |airyZero (N + 1)|
  h3 : (N : ℝ) ^ (-(1 / 3) : ℝ) / 3 ≤ R - |airyZero N|
  h4 : (N : ℝ) ^ (-(1 / 3) : ℝ) / 3 ≤ |airyZero (N + 1)| - R
  hKd : 0 ≤ Kd
  hKe : 0 ≤ Ke
  hKl : 0 ≤ Kl
  hlam0 : 0 < lam
  hlam1 : lam ≤ 1
  hlamN : lam ≤ Kl * (N : ℝ) ^ (-(2 / 3) : ℝ)
  hδ : ∀ k : ℕ, 2 ≤ k → |airyZero k - us k| ≤ Kd * lam * (k : ℝ) ^ (-(2 / 3) : ℝ)
  hε : ∀ k : ℕ, 2 ≤ k → es k ^ 2 ≤ Ke * lam
  hH : AiryProdTailHypothesis 1 us es

/-- `A_k = |R - |a_k||`. -/
noncomputable def Ac (R : ℝ) (k : ℕ) : ℝ := |R - (|airyZero k|)|

/-- `β_k = (5/π) N^{1/3} k^{1/3}`. -/
noncomputable def βc (N k : ℕ) : ℝ := 5 / π * (N : ℝ) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ)

/-- The first-order term `2 K_d λ k^{-2/3}/A_k`. -/
noncomputable def tcon (R Kd lam : ℝ) (k : ℕ) : ℝ := 2 * Kd * lam * (k : ℝ) ^ (-(2 / 3) : ℝ) / Ac R k

/-- The second-order term `E_1 λ/(A_k² + β_k²(θ-π)²)`. -/
noncomputable def tvar (N : ℕ) (R Kd Ke lam : ℝ) (k : ℕ) (θ : ℝ) : ℝ :=
  (Kd ^ 2 + Ke) * lam / (Ac R k ^ 2 + βc N k ^ 2 * (θ - π) ^ 2)

/-- The majorant `S_b(θ)`. -/
noncomputable def Sb (N : ℕ) (R Kd Ke lam : ℝ) (θ : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (2 * N - 1), (tcon R Kd lam (1 + 1 + m) + tvar N R Kd Ke lam (1 + 1 + m) θ) +
    4 * (Kd + (Kd ^ 2 + Ke)) * lam * (3 * (N : ℝ) ^ (-(1 / 3) : ℝ))

namespace CircHyp

variable {N : ℕ} {R : ℝ} {us es : ℕ → ℝ} {Kd Ke Kl lam : ℝ}

lemma R_pos (h : CircHyp N R us es Kd Ke Kl lam) : 0 < R :=
  lt_of_le_of_lt (abs_nonneg _) h.h1

lemma Ac_ge (h : CircHyp N R us es Kd Ke Kl lam) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N) :
    (N : ℝ) ^ (-(1 / 3) : ℝ) * (1 + |(k : ℝ) - N|) / 6 ≤ Ac R k :=
  dist_lower h.hN h.h1 h.h2 h.h3 h.h4 hk1 hk2

lemma Ac_pos (h : CircHyp N R us es Kd Ke Kl lam) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N) : 0 < Ac R k := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by have := h.hN; omega : 0 < N)
  have := h.Ac_ge hk1 hk2
  have hs : 0 < (N : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hN0 _
  have : 0 < (N : ℝ) ^ (-(1 / 3) : ℝ) * (1 + |(k : ℝ) - N|) / 6 := by positivity
  linarith

/-- `A_k ≤ ‖u - a_k‖` on the circle. -/
lemma Ac_le_dist (h : CircHyp N R us es Kd Ke Kl lam) (k : ℕ) (θ : ℝ) :
    Ac R k ≤ ‖circleMap 0 R θ - (airyZero k : ℂ)‖ := by
  have hn : ‖circleMap 0 R θ‖ = R := by rw [norm_circleMap_zero, abs_of_pos h.R_pos]
  have := abs_norm_sub_norm_le (circleMap 0 R θ) (airyZero k : ℂ)
  rw [hn, Complex.norm_real, Real.norm_eq_abs] at this
  exact this

/-- `A_k² + β_k²(θ-π)² ≤ ‖u - a_k‖²` on the circle. -/
lemma Ac_sq_le_dist (h : CircHyp N R us es Kd Ke Kl lam) {k : ℕ} (hk2 : 2 ≤ k) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 2 * π) :
    Ac R k ^ 2 + βc N k ^ 2 * (θ - π) ^ 2 ≤ ‖circleMap 0 R θ - (airyZero k : ℂ)‖ ^ 2 := by
  have hR := h.R_pos
  have hr : 0 ≤ |airyZero k| := abs_nonneg _
  have hc := circle_dist_sq hR.le hr hθ0 hθ1
  have e : ((-(|airyZero k|) : ℝ) : ℂ) = (airyZero k : ℂ) := by
    rw [abs_of_neg (airyZero_neg k)]; simp
  rw [e] at hc
  have hN2 : 5 / 2 * (N : ℝ) ^ (2 / 3 : ℝ) ≤ R := radius_lower (by have := h.hN; omega) h.h1
  have hk : 5 / 2 * (k : ℝ) ^ (2 / 3 : ℝ) ≤ |airyZero k| := zero_lower hk2
  have hβ : βc N k ^ 2 ≤ 4 * R * |airyZero k| / π ^ 2 := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by have := h.hN; omega : 0 < N)
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have e1 : βc N k ^ 2 = 25 / π ^ 2 * ((N : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ)) := by
      unfold βc
      have a1 : ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (N : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
      have a2 : ((k : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (k : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]; norm_num
      rw [mul_pow, mul_pow, a1, a2, div_pow]; ring
    rw [e1]
    have p1 : 0 ≤ (N : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hN0.le _
    have p2 : 0 ≤ (k : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hk0.le _
    have : 25 * ((N : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ)) ≤ 4 * R * |airyZero k| := by
      nlinarith only [mul_le_mul hN2 hk (by positivity) hR.le, p1, p2]
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
    exact this
  have hth : 0 ≤ (θ - π) ^ 2 := sq_nonneg _
  have hA : Ac R k ^ 2 = (R - |airyZero k|) ^ 2 := by unfold Ac; rw [sq_abs]
  rw [hA]
  nlinarith only [hc, mul_le_mul_of_nonneg_right hβ hth]

/-- For `k > 2N`: `k^{2/3}/2 ≤ ‖u - a_k‖`. -/
lemma dist_tail' (h : CircHyp N R us es Kd Ke Kl lam) {k : ℕ} (hk : 2 * N < k) (θ : ℝ) :
    (k : ℝ) ^ (2 / 3 : ℝ) / 2 ≤ ‖circleMap 0 R θ - (airyZero k : ℂ)‖ := by
  have hn : ‖circleMap 0 R θ‖ = R := by rw [norm_circleMap_zero, abs_of_pos h.R_pos]
  have := norm_sub_norm_le (airyZero k : ℂ) (circleMap 0 R θ)
  rw [hn, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] at this
  exact (dist_tail h.hN h.h2 hk).trans this

lemma ne_zero_k (h : CircHyp N R us es Kd Ke Kl lam) {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) :
    circleMap 0 R θ ≠ (airyZero k : ℂ) := by
  intro heq
  by_cases hk2 : k ≤ 2 * N
  · have := h.Ac_le_dist k θ
    rw [heq, sub_self, norm_zero] at this
    linarith [h.Ac_pos hk hk2]
  · have := h.dist_tail' (by omega : 2 * N < k) θ
    rw [heq, sub_self, norm_zero] at this
    have : 0 < (k : ℝ) ^ (2 / 3 : ℝ) / 2 := by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    linarith

/-- The bound for one factor. -/
lemma factor_bound (h : CircHyp N R us es Kd Ke Kl lam) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 2 * π) {k : ℕ}
    (hk : 2 ≤ k) :
    ‖airyProdFactor us es k (circleMap 0 R θ) - 1‖ ≤
      if k ≤ 2 * N then tcon R Kd lam k + tvar N R Kd Ke lam k θ
      else 4 * (Kd + (Kd ^ 2 + Ke)) * lam * (k : ℝ) ^ (-(4 / 3) : ℝ) := by
  have hne := h.ne_zero_k (by omega : 1 ≤ k) θ
  have hfb := factor_sub_one_norm (e := es k) (v := us k) hne
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hδ := h.hδ k hk
  have hε := h.hε k hk
  have hl0 := h.hlam0
  have hl1 := h.hlam1
  have hq1 : (k : ℝ) ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk1 (by norm_num)
  have hq0 : 0 ≤ (k : ℝ) ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hk0.le _
  have hΔ : 0 ≤ Kd * lam * (k : ℝ) ^ (-(2 / 3) : ℝ) := by have := h.hKd; positivity
  -- numerator bound
  have hnum : (airyZero k - us k) ^ 2 + es k ^ 2 ≤ (Kd ^ 2 + Ke) * lam := by
    have h1 : (airyZero k - us k) ^ 2 ≤ (Kd * lam * (k : ℝ) ^ (-(2 / 3) : ℝ)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hδ 2
    have h2 : (Kd * lam * (k : ℝ) ^ (-(2 / 3) : ℝ)) ^ 2 ≤ Kd ^ 2 * lam := by
      calc (Kd * lam * (k : ℝ) ^ (-(2 / 3) : ℝ)) ^ 2 = Kd ^ 2 * lam * (lam * ((k : ℝ) ^ (-(2 / 3) : ℝ)) ^ 2) := by ring
        _ ≤ Kd ^ 2 * lam * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : ((k : ℝ) ^ (-(2 / 3) : ℝ)) ^ 2 ≤ 1 := pow_le_one₀ hq0 hq1
          nlinarith only [this, hl0, hl1, sq_nonneg ((k : ℝ) ^ (-(2 / 3) : ℝ)), mul_le_mul hl1 this (sq_nonneg _) zero_le_one]
        _ = Kd ^ 2 * lam := by ring
    nlinarith only [h1, h2, hε]
  have hnum0 : 0 ≤ (airyZero k - us k) ^ 2 + es k ^ 2 := by positivity
  split_ifs with hk2
  · have hA := h.Ac_pos (by omega) hk2
    have hD1 := h.Ac_le_dist k θ
    have hD2 := h.Ac_sq_le_dist hk hθ0 hθ1
    have hDp : 0 < ‖circleMap 0 R θ - (airyZero k : ℂ)‖ := lt_of_lt_of_le hA hD1
    refine hfb.trans (add_le_add ?_ ?_)
    · unfold tcon
      calc 2 * |airyZero k - us k| / ‖circleMap 0 R θ - (airyZero k : ℂ)‖
          ≤ 2 * (Kd * lam * (k : ℝ) ^ (-(2 / 3) : ℝ)) / Ac R k := by
            refine div_le_div₀ (by positivity) (by linarith) hA hD1
        _ = _ := by ring
    · unfold tvar
      have hpos : 0 < Ac R k ^ 2 + βc N k ^ 2 * (θ - π) ^ 2 := by positivity
      calc ((airyZero k - us k) ^ 2 + es k ^ 2) / ‖circleMap 0 R θ - (airyZero k : ℂ)‖ ^ 2
          ≤ ((Kd ^ 2 + Ke) * lam) / ‖circleMap 0 R θ - (airyZero k : ℂ)‖ ^ 2 :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ _ := by
            apply div_le_div_of_nonneg_left (by have := h.hKd; have := h.hKe; positivity) hpos hD2
  · have hlt : 2 * N < k := by omega
    have hD := h.dist_tail' hlt θ
    have hp : 0 < (k : ℝ) ^ (2 / 3 : ℝ) / 2 := by positivity
    have hDp : 0 < ‖circleMap 0 R θ - (airyZero k : ℂ)‖ := lt_of_lt_of_le hp hD
    have e1 : (k : ℝ) ^ (-(4 / 3) : ℝ) = ((k : ℝ) ^ (-(2 / 3) : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]; norm_num
    have e2 : ((k : ℝ) ^ (2 / 3 : ℝ) / 2)⁻¹ = 2 * (k : ℝ) ^ (-(2 / 3) : ℝ) := by
      rw [inv_div, Real.rpow_neg hk0.le]; field_simp
    have hDi : 1 / ‖circleMap 0 R θ - (airyZero k : ℂ)‖ ≤ 2 * (k : ℝ) ^ (-(2 / 3) : ℝ) := by
      rw [← e2, ← one_div]
      exact one_div_le_one_div_of_le hp hD
    have hKd := h.hKd
    have hKe := h.hKe
    refine hfb.trans ?_
    have t1 : 2 * |airyZero k - us k| / ‖circleMap 0 R θ - (airyZero k : ℂ)‖ ≤
        2 * (Kd * lam * (k : ℝ) ^ (-(2 / 3) : ℝ)) * (2 * (k : ℝ) ^ (-(2 / 3) : ℝ)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul (by linarith) hDi (by positivity) (by positivity)
    have t2 : ((airyZero k - us k) ^ 2 + es k ^ 2) / ‖circleMap 0 R θ - (airyZero k : ℂ)‖ ^ 2 ≤
        (Kd ^ 2 + Ke) * lam * (2 * (k : ℝ) ^ (-(2 / 3) : ℝ)) ^ 2 := by
      rw [div_eq_mul_one_div, ← one_div_pow]
      exact mul_le_mul hnum (pow_le_pow_left₀ (by positivity) hDi 2) (by positivity) (by positivity)
    rw [e1]
    nlinarith only [t1, t2]

lemma tcon_nonneg (h : CircHyp N R us es Kd Ke Kl lam) (k : ℕ) : 0 ≤ tcon R Kd lam k := by
  unfold tcon
  have := h.hKd; have := h.hlam0
  have : 0 ≤ Ac R k := abs_nonneg _
  positivity

lemma tvar_nonneg (h : CircHyp N R us es Kd Ke Kl lam) (k : ℕ) (θ : ℝ) : 0 ≤ tvar N R Kd Ke lam k θ := by
  unfold tvar
  have := h.hKd; have := h.hKe; have := h.hlam0
  have : 0 ≤ Ac R k := abs_nonneg _
  positivity

lemma Sb_ge_tail (h : CircHyp N R us es Kd Ke Kl lam) :
    0 ≤ 4 * (Kd + (Kd ^ 2 + Ke)) * lam * (3 * (N : ℝ) ^ (-(1 / 3) : ℝ)) := by
  have := h.hKd; have := h.hKe; have := h.hlam0
  have : 0 ≤ (N : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  positivity

set_option linter.deprecated false in
/-- **The Airy product tail on the circle**: `‖T(u) - 1‖ ≤ exp (S_b(θ)) - 1`. -/
lemma tail_sub_one_le (h : CircHyp N R us es Kd Ke Kl lam) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 2 * π) :
    ‖airyProdTail 1 us es (circleMap 0 R θ) - 1‖ ≤ Real.exp (Sb N R Kd Ke lam θ) - 1 := by
  classical
  have hN1 : 1 ≤ N := by have := h.hN; omega
  refine airyProdTail_sub_one_le h.hH (fun k hk => h.ne_zero_k (by omega) θ)
    (b := fun m => if 1 + 1 + m ≤ 2 * N then tcon R Kd lam (1 + 1 + m) + tvar N R Kd Ke lam (1 + 1 + m) θ
      else 4 * (Kd + (Kd ^ 2 + Ke)) * lam * (((1 + 1 + m : ℕ) : ℝ)) ^ (-(4 / 3) : ℝ)) (fun m => ?_) (fun s => ?_)
  · exact h.factor_bound hθ0 hθ1 (by omega)
  · set Mt := 4 * (Kd + (Kd ^ 2 + Ke)) * lam with hMt
    have hMt0 : 0 ≤ Mt := by have := h.hKd; have := h.hKe; have := h.hlam0; positivity
    rw [← Finset.sum_filter_add_sum_filter_not s (fun m => 1 + 1 + m ≤ 2 * N)]
    unfold Sb
    refine add_le_add ?_ ?_
    · rw [Finset.sum_congr rfl (fun m hm => if_pos (Finset.mem_filter.mp hm).2)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun m _ _ => add_nonneg (h.tcon_nonneg _) (h.tvar_nonneg _ _))
      have := (Finset.mem_filter.mp hm).2
      rw [Finset.mem_range]; omega
    · rw [Finset.sum_congr rfl (fun m hm => if_neg (Finset.mem_filter.mp hm).2)]
      set F := s.filter (fun m => ¬ 1 + 1 + m ≤ 2 * N)
      have hinj : Set.InjOn (fun m : ℕ => 1 + 1 + m) F := fun a _ b _ hab => by simpa using hab
      have himg : ∑ m ∈ F, Mt * (((1 + 1 + m : ℕ) : ℝ)) ^ (-(4 / 3) : ℝ) =
          ∑ k ∈ F.image (fun m : ℕ => 1 + 1 + m), Mt * ((k : ℕ) : ℝ) ^ (-(4 / 3) : ℝ) := by
        rw [Finset.sum_image hinj]
      rw [himg, ← Finset.mul_sum]
      have hsub : F.image (fun m : ℕ => 1 + 1 + m) ⊆ Finset.Ioc (2 * N) (s.sup (fun m => 1 + 1 + m)) := by
        intro k hk
        rw [Finset.mem_image] at hk
        obtain ⟨m, hm, rfl⟩ := hk
        rw [Finset.mem_filter] at hm
        rw [Finset.mem_Ioc]
        exact ⟨by omega, Finset.le_sup (f := fun m => 1 + 1 + m) hm.1⟩
      have h3 := sum_tail_four_thirds hN1 (s.sup (fun m => 1 + 1 + m))
      have h4 : ∑ k ∈ F.image (fun m : ℕ => 1 + 1 + m), ((k : ℕ) : ℝ) ^ (-(4 / 3) : ℝ) ≤ 3 * (N : ℝ) ^ (-(1 / 3) : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans h3
      exact mul_le_mul_of_nonneg_left h4 hMt0

end CircHyp

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
