module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimatesA4
public import FormalResearch.ModularBootstrap.Upper.Window.Product
public import FormalResearch.Special.AiryCftZeros
public import FormalResearch.Special.AiryZeroSpacing
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Arc

/-!
# FIVE-U assembly A4: the Airy slope on cell 1 and the closeness of the window tail (inputs of `E8cellFirst`)

* `airy_ratio_lower`: `∃ c_A > 0`, `c_A (v - |a_1|)² ≤ Ai(-v)²` on `[|a_1|/2, (|a_1| + |a_2|)/2]` and
  `c_A ≤ Ai'(a_1)²` (the slope at the simple zero; `Ai(u)/(u - a_1)` is continuous and zero-free on the compact `u`-interval).
* `tail_close`: at a real point `u` away from the zeros `a_k` (`k ≥ 2`), if the window factors satisfy
  `|p_m - 1| ≤ g_m` with summable `g`, then `‖airyProdTail 1 u_k ε_k u - 1‖ ≤ exp(∑ g) - 1`.

Class: proved.
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4Prod

open FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Window
  FormalResearch.ModularBootstrap.FiveTerm.UpperE8

/-- `Ai(u)/(u - a_1)` (with the value `Ai'(a_1)` at `a_1`) is continuous and zero-free on `[-(|a_1|+|a_2|)/2, a_1/2]`. -/
theorem airy_ratio_lower : ∃ cA : ℝ, 0 < cA ∧
    (∀ v : ℝ, |airyZero 1| / 2 ≤ v → v ≤ (|airyZero 1| + |airyZero 2|) / 2 →
      cA * (v - |airyZero 1|) ^ 2 ≤ airyAi (-v) ^ 2) ∧ cA ≤ airyAi' (airyZero 1) ^ 2 := by
  have h1 : airyZero 1 < 0 := airyZero_neg 1
  have h2 : airyZero 2 < airyZero 1 := airyZero_lt_of_lt le_rfl (by norm_num)
  have ha1 : |airyZero 1| = -airyZero 1 := abs_of_neg h1
  have ha2 : |airyZero 2| = -airyZero 2 := abs_of_neg (airyZero_neg 2)
  set a : ℝ := airyZero 1 with ha
  set q : ℝ → ℝ := dslope airyAi a with hq
  have hdiff : ∀ x : ℝ, DifferentiableAt ℝ airyAi x := fun x => (hasDerivAt_airyAi x).differentiableAt
  have hAa : airyAi a = 0 := airyAi_airyZero 1
  have hqeq : ∀ x : ℝ, x ≠ a → q x = airyAi x / (x - a) := fun x hx => by
    rw [hq, dslope_of_ne _ hx, slope_def_field, hAa, sub_zero]
  have hqc : ContinuousOn q (Icc (-((|airyZero 1| + |airyZero 2|) / 2)) (a / 2)) := by
    intro x _
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hx : x = a
    · subst hx
      exact (continuousAt_dslope_same).2 (hdiff _)
    · exact (continuousAt_dslope_of_ne hx).2 (hdiff x).continuousAt
  have hqne : ∀ x ∈ Icc (-((|airyZero 1| + |airyZero 2|) / 2)) (a / 2), q x ≠ 0 := by
    intro x hx
    by_cases hxa : x = a
    · subst hxa
      simp only [hq, dslope_same, deriv_airyAi]
      intro h0
      exact airyAi_ne_zero_of_deriv_zero h0 (airyAi_airyZero 1)
    · rw [hqeq x hxa]
      have hxa' : x - a ≠ 0 := sub_ne_zero.mpr hxa
      refine div_ne_zero (fun h0 => ?_) hxa'
      have hx0 : x ≤ 0 := by linarith only [hx.2, h1]
      obtain ⟨n, hn, rfl⟩ := exists_airyZero_eq h0 hx0
      rcases Nat.lt_or_ge 1 n with hn1 | hn1
      · have : airyZero n ≤ airyZero 2 := by
          rcases (show n = 2 ∨ 2 < n by omega) with h | h
          · rw [h]
          · exact (airyZero_lt_of_lt (n := 2) (m := n) (by norm_num) h).le
        have h3 := hx.1
        rw [ha1, ha2] at h3
        linarith only [this, h3, h2]
      · have hn1' : n = 1 := le_antisymm hn1 hn
        subst hn1'
        exact absurd rfl hxa
  obtain ⟨x0, hx0, hmin⟩ := (isCompact_Icc (a := -((|airyZero 1| + |airyZero 2|) / 2)) (b := a / 2)).exists_isMinOn
    (⟨a, Set.mem_Icc.2 ⟨by rw [ha1, ha2]; linarith only [h2, h1], by linarith only [h1]⟩⟩ : (Icc (-((|airyZero 1| + |airyZero 2|) / 2)) (a / 2)).Nonempty)
    (hqc.pow 2)
  have hpos : 0 < q x0 ^ 2 := by have := hqne x0 hx0; positivity
  refine ⟨q x0 ^ 2, hpos, fun v hv1 hv2 => ?_, ?_⟩
  · have hu : -v ∈ Icc (-((|airyZero 1| + |airyZero 2|) / 2)) (a / 2) :=
      ⟨by linarith only [hv2], by rw [ha1] at hv1; linarith only [hv1]⟩
    have hm := hmin hu
    simp only [Pi.pow_apply] at hm
    by_cases hva : -v = a
    · rw [hva, ha1]
      have : v = -a := by linarith only [hva]
      rw [this]; ring_nf; positivity
    · have e : airyAi (-v) = q (-v) * (-v - a) := by
        rw [hqeq _ hva]
        have : -v - a ≠ 0 := sub_ne_zero.mpr hva
        field_simp
      rw [e, mul_pow, ha1]
      have hsq : (-v - a) ^ 2 = (v - -a) ^ 2 := by ring
      rw [hsq]
      exact mul_le_mul_of_nonneg_right hm (sq_nonneg _) |>.trans_eq' (by ring)
  · have e : q a = airyAi' a := by simp only [hq, dslope_same, deriv_airyAi]
    have hm := hmin (show a ∈ Icc (-((|airyZero 1| + |airyZero 2|) / 2)) (a / 2) from
      Set.mem_Icc.2 ⟨by rw [ha1, ha2]; linarith only [h2, h1], by linarith only [h1]⟩)
    have hm' : q x0 ^ 2 ≤ q a ^ 2 := hm
    rw [e] at hm'
    exact hm'

/-- **Closeness of the window tail.**  At a real `u` which is no `a_k` (`k ≥ 2`): if `|p_m - 1| ≤ g_m` for the real
factors `p_m` of `airyProdTail 1` and `g` is summable with `∑ g ≤ S`, then `‖tail - 1‖ ≤ exp S - 1`. -/
theorem tail_close {uS eS : ℕ → ℝ} (hH : AiryProdTailHypothesis 1 uS eS) {u : ℝ}
    (hne : ∀ k : ℕ, 1 < k → u ≠ airyZero k) {g : ℕ → ℝ} (hg : Summable g)
    (hb : ∀ m : ℕ, |((u - uS (1 + 1 + m)) ^ 2 + eS (1 + 1 + m) ^ 2) / (u - airyZero (1 + 1 + m)) ^ 2 - 1| ≤ g m)
    {S : ℝ} (hS : ∑' m, g m ≤ S) :
    ‖airyProdTail 1 uS eS (u : ℂ) - 1‖ ≤ Real.exp S - 1 := by
  have hne' : ∀ k : ℕ, 1 < k → (u : ℂ) ≠ (airyZero k : ℂ) := fun k hk h =>
    hne k hk (Complex.ofReal_injective h)
  have hP := hasProd_airyProdTail hH hne'
  have hg0 : ∀ m, 0 ≤ g m := fun m => (abs_nonneg _).trans (hb m)
  have hbound : ∀ s : Finset ℕ,
      ‖∏ b ∈ s, airyProdFactor uS eS (1 + 1 + b) (u : ℂ) - 1‖ ≤ Real.exp S - 1 := by
    intro s
    have h := norm_prod_sub_one_le s (fun m => airyProdFactor uS eS (1 + 1 + m) (u : ℂ) - 1)
    simp only [add_sub_cancel] at h
    refine h.trans ?_
    have hsm : ∑ i ∈ s, ‖airyProdFactor uS eS (1 + 1 + i) (u : ℂ) - 1‖ ≤ S := by
      calc ∑ i ∈ s, ‖airyProdFactor uS eS (1 + 1 + i) (u : ℂ) - 1‖ ≤ ∑ i ∈ s, g i := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [airyProdFactor_ofReal, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
              Real.norm_eq_abs]
            exact hb i
        _ ≤ ∑' m, g m := hg.sum_le_tsum _ fun m _ => hg0 m
        _ ≤ S := hS
    linarith [Real.exp_le_exp.mpr hsm]
  have ht : Tendsto (fun s : Finset ℕ => ‖∏ b ∈ s, airyProdFactor uS eS (1 + 1 + b) (u : ℂ) - 1‖) atTop
      (𝓝 ‖airyProdTail 1 uS eS (u : ℂ) - 1‖) :=
    ((continuous_norm.comp (continuous_id.sub continuous_const)).tendsto _).comp hP
  exact le_of_tendsto' ht hbound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Prod.airy_ratio_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_ratio_lower

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Prod.tail_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tail_close

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4Prod
