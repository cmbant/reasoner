module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TailCauchy
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TailSum
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7SplitWin

/-!
# FIVE-U package E7, tail estimate part 2: `log wTail = O(1/c)` on the Airy window, from explicit inputs

Inputs (all explicit hypotheses; no window geometry is derived here):
* displacement `|a_k - u_k| ≤ Cs λ k^{-2/3}` and `ε_k² ≤ Ce λ` for the indices `k > f` (`λ ≥ 0`);
* a real lower bound `u - Re a_k ≥ c₀ k^{2/3}` for the points `u` of the disc `closedBall u₀ r` and `k > f`;
* smallness `3 K f^{-1/3} ≤ 1/4`, where `K = 2 Cs λ/c₀ + (Cs² λ² + Ce λ)/c₀²`.

Conclusion (`airy_tail_spec`): with `S = 3 K f^{-1/3}`, the bounds of `airy_tail_cauchy` hold:
`|Re T(u₀) - 1| ≤ 2S`, `|∂_u Re T(u₀)| ≤ 2S/r`, `|log Re T(u₀)| + |∂_u log Re T(u₀)| ≤ 4S(1 + 1/r)`.
Since `S` is linear in `λ` up to a `λ²` term and `f^{-1/3}`, with `f ≍ c` and `λ ≍ c^{-2/3}` this gives `O(1/c)`
(the E7 agent discharges the inputs and this rate).  `wTail_log_bound` is the same statement for `wTail P c K`.
Class: proved (modulo the displayed hypotheses).
-/

@[expose] public section

open Complex Metric Set Filter Topology
open FormalResearch.ModularBootstrap.Upper.Window FormalResearch.Special
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Window
  FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE8 FormalResearch.ModularBootstrap.FiveTerm.UpperE1

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

/-- The constant `K = 2 Cs λ/c₀ + (Cs² λ² + Ce λ)/c₀²` of the per-factor bound `‖factor - 1‖ ≤ K t⁴`. -/
noncomputable def tailConst (Cs lam Ce c₀ : ℝ) : ℝ :=
  2 * (Cs * lam) / c₀ + ((Cs * lam) ^ 2 + Ce * lam) / c₀ ^ 2

/-- The bound `S = 3 K f^{-1/3}` for the tail sum. -/
noncomputable def tailBoundS (f : ℕ) (Cs lam Ce c₀ : ℝ) : ℝ :=
  3 * tailConst Cs lam Ce c₀ * (f : ℝ) ^ (-(1 / 3 : ℝ))

/-- Algebra of one factor: if `|δ| ≤ A t²`, `e² ≤ B` and `D ≥ c₀/t²` then
`|2δ/D + (δ²+e²)/D²| ≤ (2A/c₀ + (A²+B)/c₀²) t⁴` for `0 < t ≤ 1`. -/
lemma tail_factor_alg {t δ e2 D c₀ A B : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hc : 0 < c₀)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ0 : 0 ≤ δ) (hδ : δ ≤ A * t ^ 2) (he : e2 ≤ B)
    (hD : c₀ / t ^ 2 ≤ D) :
    2 * δ / D + (δ ^ 2 + e2) / D ^ 2 ≤ (2 * A / c₀ + (A ^ 2 + B) / c₀ ^ 2) * t ^ 4 := by
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hD' : c₀ ≤ D * t ^ 2 := (div_le_iff₀ (by positivity)).1 hD
  have hu0 : 0 ≤ 1 / D := by positivity
  have hu : 1 / D ≤ t ^ 2 * (1 / c₀) := by
    rw [div_le_iff₀ hDpos, show t ^ 2 * (1 / c₀) * D = (D * t ^ 2) / c₀ by ring, le_div_iff₀ hc]
    linarith
  have hsq : δ ^ 2 ≤ A ^ 2 * t ^ 4 := by
    have h := mul_le_mul hδ hδ hδ0 (by positivity : 0 ≤ A * t ^ 2)
    nlinarith [h]
  have hq : δ ^ 2 + e2 ≤ A ^ 2 * t ^ 4 + B := by linarith
  have hu2 : (1 / D) ^ 2 ≤ t ^ 4 * (1 / c₀) ^ 2 := by
    have h := mul_le_mul hu hu hu0 (by positivity : (0 : ℝ) ≤ t ^ 2 * (1 / c₀))
    nlinarith [h]
  have ht4 : t ^ 4 ≤ 1 := pow_le_one₀ ht0.le ht1
  have ht8 : t ^ 8 ≤ t ^ 4 := by
    have : t ^ 8 = t ^ 4 * t ^ 4 := by ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ht4
  have p1 : 2 * δ * (1 / D) ≤ 2 * A * t ^ 4 * (1 / c₀) := by
    have h1 : 2 * δ * (1 / D) ≤ 2 * δ * (t ^ 2 * (1 / c₀)) := mul_le_mul_of_nonneg_left hu (by linarith)
    have h2 : 2 * δ * (t ^ 2 * (1 / c₀)) ≤ 2 * (A * t ^ 2) * (t ^ 2 * (1 / c₀)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc 2 * δ * (1 / D) ≤ 2 * δ * (t ^ 2 * (1 / c₀)) := h1
      _ ≤ 2 * (A * t ^ 2) * (t ^ 2 * (1 / c₀)) := h2
      _ = 2 * A * t ^ 4 * (1 / c₀) := by ring
  have p2 : (δ ^ 2 + e2) * (1 / D) ^ 2 ≤ (A ^ 2 + B) * t ^ 4 * (1 / c₀) ^ 2 := by
    calc (δ ^ 2 + e2) * (1 / D) ^ 2 ≤ (A ^ 2 * t ^ 4 + B) * (t ^ 4 * (1 / c₀) ^ 2) :=
          mul_le_mul hq hu2 (by positivity) (by positivity)
      _ = (A ^ 2 * t ^ 8 + B * t ^ 4) * (1 / c₀) ^ 2 := by ring
      _ ≤ (A ^ 2 * t ^ 4 + B * t ^ 4) * (1 / c₀) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          have : A ^ 2 * t ^ 8 ≤ A ^ 2 * t ^ 4 := mul_le_mul_of_nonneg_left ht8 (sq_nonneg A)
          linarith
      _ = (A ^ 2 + B) * t ^ 4 * (1 / c₀) ^ 2 := by ring
  rw [show 2 * δ / D = 2 * δ * (1 / D) by ring, show (δ ^ 2 + e2) / D ^ 2 = (δ ^ 2 + e2) * (1 / D) ^ 2 by ring]
  calc 2 * δ * (1 / D) + (δ ^ 2 + e2) * (1 / D) ^ 2
      ≤ 2 * A * t ^ 4 * (1 / c₀) + (A ^ 2 + B) * t ^ 4 * (1 / c₀) ^ 2 := add_le_add p1 p2
    _ = (2 * A / c₀ + (A ^ 2 + B) / c₀ ^ 2) * t ^ 4 := by ring

/-- Per-index bound: for `1 ≤ k` and `z` with `c₀ k^{2/3} ≤ Re z - a_k`, the factor minus one is at most `K t⁴`
with `t = k^{-1/3}`. -/
lemma tail_factor_k {uSite epsU : ℕ → ℝ} {Cs lam Ce c₀ : ℝ} (hCs : 0 ≤ Cs) (hlam : 0 ≤ lam)
    (hCe : 0 ≤ Ce) (hc₀ : 0 < c₀) {k : ℕ} (hk : 1 ≤ k)
    (hd : |airyZero k - uSite k| ≤ Cs * lam * (k : ℝ) ^ (-(2 / 3 : ℝ)))
    (he : epsU k ^ 2 ≤ Ce * lam) {z : ℂ}
    (hz : c₀ * (k : ℝ) ^ (2 / 3 : ℝ) ≤ z.re - airyZero k) :
    ‖airyProdFactor uSite epsU k z - 1‖ ≤
      tailConst Cs lam Ce c₀ * ((k : ℝ) ^ (-(1 / 3 : ℝ))) ^ 4 := by
  have hx1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hx0 : (0 : ℝ) < (k : ℝ) := by linarith
  have ht0 : 0 < (k : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hx0 _
  have ht1 : (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
  have hs : (k : ℝ) ^ (-(2 / 3 : ℝ)) = ((k : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 := by
    rw [← Real.rpow_mul_natCast hx0.le]; norm_num
  have hinv : (k : ℝ) ^ (2 / 3 : ℝ) = (((k : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2)⁻¹ := by
    rw [← hs, Real.rpow_neg hx0.le, inv_inv]
  have hne : z ≠ (airyZero k : ℂ) := by
    intro h
    have hre : z.re = airyZero k := by rw [h]; simp
    have : 0 < c₀ * (k : ℝ) ^ (2 / 3 : ℝ) := by positivity
    linarith
  have hfac := factor_sub_one_norm (u := z) (a := airyZero k) (v := uSite k) (e := epsU k) hne
  have hsq : (airyZero k - uSite k) ^ 2 = |airyZero k - uSite k| ^ 2 := (sq_abs _).symm
  rw [hsq] at hfac
  have hD : c₀ / ((k : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 ≤ ‖z - (airyZero k : ℂ)‖ := by
    have hre : z.re - airyZero k ≤ ‖z - (airyZero k : ℂ)‖ := by
      have := Complex.re_le_norm (z - (airyZero k : ℂ))
      simpa using this
    have e : c₀ / ((k : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 = c₀ * (k : ℝ) ^ (2 / 3 : ℝ) := by
      rw [hinv, div_eq_mul_inv]
    linarith
  have hδ : |airyZero k - uSite k| ≤ (Cs * lam) * ((k : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 := by
    rw [← hs]; exact hd
  have hA : 0 ≤ Cs * lam := mul_nonneg hCs hlam
  have hB : 0 ≤ Ce * lam := mul_nonneg hCe hlam
  have halg := tail_factor_alg (t := (k : ℝ) ^ (-(1 / 3 : ℝ))) (δ := |airyZero k - uSite k|)
    (e2 := epsU k ^ 2) (D := ‖z - (airyZero k : ℂ)‖) (c₀ := c₀) (A := Cs * lam) (B := Ce * lam)
    ht0 ht1 hc₀ hA hB (abs_nonneg _) hδ he hD
  unfold airyProdFactor
  unfold tailConst
  exact hfac.trans halg

/-- **Airy window tail from explicit inputs.** With `S = 3 K f^{-1/3}` (`tailBoundS`), `|Re T(u₀) - 1| ≤ 2S`,
`|∂_u Re T(u₀)| ≤ 2S/r` and `|log Re T(u₀)| + |∂_u log Re T(u₀)| ≤ 4S(1 + 1/r)`, where `T` is the Airy product tail
`airyProdTail f`. -/
theorem airy_tail_spec {f : ℕ} (hf : 1 ≤ f) {uSite epsU : ℕ → ℝ}
    (hH : AiryProdTailHypothesis f uSite epsU) {Cs lam Ce c₀ : ℝ}
    (hCs : 0 ≤ Cs) (hlam : 0 ≤ lam) (hCe : 0 ≤ Ce) (hc₀ : 0 < c₀)
    (hdisp : ∀ k : ℕ, f < k → |airyZero k - uSite k| ≤ Cs * lam * (k : ℝ) ^ (-(2 / 3 : ℝ)))
    (heps : ∀ k : ℕ, f < k → epsU k ^ 2 ≤ Ce * lam)
    (u₀ : ℝ) {r : ℝ} (hr : 0 < r)
    (hlow : ∀ z ∈ closedBall (u₀ : ℂ) r, ∀ k : ℕ, f < k →
      c₀ * (k : ℝ) ^ (2 / 3 : ℝ) ≤ z.re - airyZero k)
    (hsmall : tailBoundS f Cs lam Ce c₀ ≤ 1 / 4) :
    |(airyProdTail f uSite epsU u₀).re - 1| ≤ 2 * tailBoundS f Cs lam Ce c₀ ∧
      |deriv (fun u : ℝ => (airyProdTail f uSite epsU u).re) u₀| ≤ 2 * tailBoundS f Cs lam Ce c₀ / r ∧
      |Real.log (airyProdTail f uSite epsU u₀).re| +
          |deriv (fun u : ℝ => Real.log (airyProdTail f uSite epsU u).re) u₀| ≤
        4 * tailBoundS f Cs lam Ce c₀ * (1 + 1 / r) := by
  have hK0 : 0 ≤ tailConst Cs lam Ce c₀ := by
    have hA : 0 ≤ Cs * lam := mul_nonneg hCs hlam
    have hB : 0 ≤ Ce * lam := mul_nonneg hCe hlam
    unfold tailConst
    exact add_nonneg (div_nonneg (by linarith) hc₀.le)
      (div_nonneg (add_nonneg (sq_nonneg _) hB) (sq_nonneg _))
  have hdisc : ∀ z ∈ closedBall (u₀ : ℂ) r, ∀ k : ℕ, f < k → z ≠ (airyZero k : ℂ) := by
    intro z hz k hk h
    have hre : z.re = airyZero k := by rw [h]; simp
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hpos : 0 < c₀ * (k : ℝ) ^ (2 / 3 : ℝ) := by positivity
    have := hlow z hz k hk
    linarith
  have hb : ∀ z ∈ closedBall (u₀ : ℂ) r, ∀ m : ℕ,
      ‖airyProdFactor uSite epsU (f + 1 + m) z - 1‖ ≤
        tailConst Cs lam Ce c₀ * (((f + 1 + m : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) ^ 4 := by
    intro z hz m
    exact tail_factor_k (k := f + 1 + m) hCs hlam hCe hc₀ (by omega) (hdisp _ (by omega))
      (heps _ (by omega)) (hlow z hz _ (by omega))
  have hS : ∀ s : Finset ℕ, ∑ m ∈ s, tailConst Cs lam Ce c₀ * (((f + 1 + m : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) ^ 4
      ≤ tailBoundS f Cs lam Ce c₀ := by
    intro s
    rw [← Finset.mul_sum]
    unfold tailBoundS
    calc _ ≤ tailConst Cs lam Ce c₀ * (3 * (f : ℝ) ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (tail_sum_t4_le hf s) hK0
      _ = 3 * tailConst Cs lam Ce c₀ * (f : ℝ) ^ (-(1 / 3 : ℝ)) := by ring
  exact airy_tail_cauchy hH u₀ hr hsmall hdisc hb hS

/-- The same bounds for the window tail `wTail P c K` (`f = 1 + K`), with the displacement and `ε` inputs
in the `k ≥ 2` form of `site_data`. -/
theorem wTail_log_bound (P : UpperParams) (c : ℝ) (K : ℕ) {Cs lam Ce c₀ : ℝ}
    (hCs : 0 ≤ Cs) (hlam : 0 ≤ lam) (hCe : 0 ≤ Ce) (hc₀ : 0 < c₀)
    (hdisp : ∀ k : ℕ, 2 ≤ k →
      |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam * (k : ℝ) ^ (-(2 / 3 : ℝ)))
    (heps : ∀ k : ℕ, 2 ≤ k → epsU P c k ^ 2 ≤ Ce * lam)
    (u₀ : ℝ) {r : ℝ} (hr : 0 < r)
    (hlow : ∀ z ∈ closedBall (u₀ : ℂ) r, ∀ k : ℕ, 1 + K < k →
      c₀ * (k : ℝ) ^ (2 / 3 : ℝ) ≤ z.re - airyZero k)
    (hsmall : tailBoundS (1 + K) Cs lam Ce c₀ ≤ 1 / 4) :
    |wTail P c K u₀ - 1| ≤ 2 * tailBoundS (1 + K) Cs lam Ce c₀ ∧
      |deriv (wTail P c K) u₀| ≤ 2 * tailBoundS (1 + K) Cs lam Ce c₀ / r ∧
      |Real.log (wTail P c K u₀)| +
          |deriv (fun u : ℝ => Real.log (wTail P c K u)) u₀| ≤
        4 * tailBoundS (1 + K) Cs lam Ce c₀ * (1 + 1 / r) := by
  have hH : AiryProdTailHypothesis (1 + K) (uSite P.toCutoffParams c) (epsU P c) :=
    tailHyp_mono (wtip_tail_hyp P c) (by omega)
  exact airy_tail_spec (by omega) hH hCs hlam hCe hc₀
    (fun k hk => hdisp k (by omega)) (fun k hk => heps k (by omega)) u₀ hr hlow hsmall

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.airy_tail_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_tail_spec

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.wTail_log_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wTail_log_bound

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The same bounds for the window tail `wTail P c K` (`f = 1 + K`), with the displacement and `ε` inputs
in the `k ≥ 2` form of `site_data`. -/
theorem wTail_log_boundOf (D : UpperDatum) (P : UpperParams) (c : ℝ) (K : ℕ) {Cs lam Ce c₀ : ℝ}
    (hCs : 0 ≤ Cs) (hlam : 0 ≤ lam) (hCe : 0 ≤ Ce) (hc₀ : 0 < c₀)
    (hdisp : ∀ k : ℕ, 2 ≤ k →
      |airyZero k - UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤ Cs * lam * (k : ℝ) ^ (-(2 / 3 : ℝ)))
    (heps : ∀ k : ℕ, 2 ≤ k → UpperE8.epsUOf D P c k ^ 2 ≤ Ce * lam)
    (u₀ : ℝ) {r : ℝ} (hr : 0 < r)
    (hlow : ∀ z ∈ closedBall (u₀ : ℂ) r, ∀ k : ℕ, 1 + K < k →
      c₀ * (k : ℝ) ^ (2 / 3 : ℝ) ≤ z.re - airyZero k)
    (hsmall : tailBoundS (1 + K) Cs lam Ce c₀ ≤ 1 / 4) :
    |wTailOf D P c K u₀ - 1| ≤ 2 * tailBoundS (1 + K) Cs lam Ce c₀ ∧
      |deriv (wTailOf D P c K) u₀| ≤ 2 * tailBoundS (1 + K) Cs lam Ce c₀ / r ∧
      |Real.log (wTailOf D P c K u₀)| +
          |deriv (fun u : ℝ => Real.log (wTailOf D P c K u)) u₀| ≤
        4 * tailBoundS (1 + K) Cs lam Ce c₀ * (1 + 1 / r) := by
  have hH : AiryProdTailHypothesis (1 + K) (UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c) (UpperE8.epsUOf D P c) :=
    tailHyp_mono (wtip_tail_hypOf D P c) (by omega)
  exact airy_tail_spec (by omega) hH hCs hlam hCe hc₀
    (fun k hk => hdisp k (by omega)) (fun k hk => heps k (by omega)) u₀ hr hlow hsmall


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.wTail_log_boundOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wTail_log_boundOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
