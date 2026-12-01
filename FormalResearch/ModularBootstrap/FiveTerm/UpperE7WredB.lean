module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7WredA

/-!
# FIVE-U package E7, part 10: the real value of the Airy window product with zero-width tail

Paper I's `airyWindowProd_eq_neg_mul_pos` assumes `ε_k ≠ 0` for every `k > f`.  The tapered window `Wtip` has `ε_k = 0` for
`k > 2 N_split` (WKB sites).  Here the hypothesis is weakened to `(u - u_k)^2 + ε_k^2 > 0` for `k > f` at the evaluation
point `u` (the proofs are Paper I's, with the positivity of the numerators taken from this hypothesis).
Class: proved.
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.Upper.Window FormalResearch.Special

lemma hasProd_skip_real_pos' {f : ℕ} {uSite epsU : ℕ → ℝ} (hH : AiryProdTailHypothesis f uSite epsU)
    {u : ℝ} (skip : ℕ → Prop) [DecidablePred skip]
    (hne : ∀ m : ℕ, ¬skip (f + 1 + m) → u ≠ airyZero (f + 1 + m))
    (hpos : ∀ m : ℕ, ¬skip (f + 1 + m) → 0 < (u - uSite (f + 1 + m)) ^ 2 + epsU (f + 1 + m) ^ 2) {Pc : ℂ}
    (hP : HasProd (fun m : ℕ => if skip (f + 1 + m) then (1 : ℂ) else
      airyProdFactor uSite epsU (f + 1 + m) (u : ℂ)) Pc) :
    ∃ P : ℝ, 0 < P ∧ Pc = (P : ℂ) := by
  set p : ℕ → ℝ := fun m => if skip (f + 1 + m) then (1 : ℝ) else
    ((u - uSite (f + 1 + m)) ^ 2 + epsU (f + 1 + m) ^ 2) / (u - airyZero (f + 1 + m)) ^ 2 with hpdef
  have hp : ∀ m, 0 < p m := by
    intro m
    by_cases hs : skip (f + 1 + m)
    · simp only [hpdef, hs, ↓reduceIte, zero_lt_one]
    · simp only [hpdef, hs, ↓reduceIte]
      have h2 : 0 < (u - airyZero (f + 1 + m)) ^ 2 := by
        have := sub_ne_zero.mpr (hne m hs)
        positivity
      exact div_pos (hpos m hs) h2
  obtain ⟨hpr, hpos'⟩ := real_tprod_pos hp (summable_abs_factor_sub_one f uSite epsU hH u skip hne)
  refine ⟨∏' m, p m, hpos', ?_⟩
  have hmap := hpr.map (Complex.ofRealHom : ℝ →* ℂ) Complex.continuous_ofReal
  have hfun : ((Complex.ofRealHom : ℝ →* ℂ) ∘ p) = fun m : ℕ => if skip (f + 1 + m) then (1 : ℂ) else
      airyProdFactor uSite epsU (f + 1 + m) (u : ℂ) := by
    funext m
    by_cases hs : skip (f + 1 + m)
    · simp [hpdef, hs]
    · simp [hpdef, hs, airyProdFactor_ofReal]
  rw [hfun] at hmap
  exact hP.unique hmap

lemma airyProdTail_real_pos' {f : ℕ} {uSite epsU : ℕ → ℝ} (hH : AiryProdTailHypothesis f uSite epsU)
    {u : ℝ} (hne : ∀ k : ℕ, f < k → u ≠ airyZero k)
    (hpos : ∀ k : ℕ, f < k → 0 < (u - uSite k) ^ 2 + epsU k ^ 2) :
    ∃ P : ℝ, 0 < P ∧ airyProdTail f uSite epsU (u : ℂ) = (P : ℂ) := by
  have hne' : ∀ k : ℕ, f < k → (u : ℂ) ≠ (airyZero k : ℂ) := fun k hk h =>
    hne k hk (Complex.ofReal_injective h)
  have hP := hasProd_airyProdTail hH hne'
  exact hasProd_skip_real_pos' hH (fun _ => False) (fun m _ => hne _ (by omega))
    (fun m _ => hpos _ (by omega)) (by simpa using hP)

lemma airyProdTailExcept_real_pos' {f n : ℕ} {uSite epsU : ℕ → ℝ}
    (hH : AiryProdTailHypothesis f uSite epsU) {u : ℝ}
    (hne : ∀ k : ℕ, f < k → k ≠ n → u ≠ airyZero k)
    (hpos : ∀ k : ℕ, f < k → k ≠ n → 0 < (u - uSite k) ^ 2 + epsU k ^ 2) :
    ∃ P : ℝ, 0 < P ∧ airyProdTailExcept f n uSite epsU (u : ℂ) = (P : ℂ) := by
  have hne' : ∀ k : ℕ, f < k → k ≠ n → (u : ℂ) ≠ (airyZero k : ℂ) := fun k hk hkn h =>
    hne k hk hkn (Complex.ofReal_injective h)
  have hP := hasProd_airyProdTailExcept (n := n) hH hne'
  exact hasProd_skip_real_pos' hH (fun k => k = n) (fun m hm => hne _ (by omega) hm)
    (fun m hm => hpos _ (by omega) hm) hP

/-- On the real line, `W^{(f)}(u) = -(u - u_f) S(u)` with `S(u) > 0`, assuming only `(u - u_k)^2 + ε_k^2 > 0` for `k > f`
at the point `u`. -/
theorem window_eq_neg_mul_pos' {f : ℕ} (uF : ℝ) {uSite epsU : ℕ → ℝ}
    (hH : AiryProdTailHypothesis f uSite epsU) (u : ℝ)
    (hpos : ∀ k : ℕ, f < k → 0 < (u - uSite k) ^ 2 + epsU k ^ 2) :
    ∃ S : ℝ, 0 < S ∧ airyWindowProd f uF uSite epsU (u : ℂ) = ((-(u - uF) * S : ℝ) : ℂ) := by
  by_cases hz : ∃ n : ℕ, 1 ≤ n ∧ u = airyZero n
  · obtain ⟨n, hn, rfl⟩ := hz
    have hderiv : airyAi' (airyZero n) ≠ 0 := fun h0 =>
      airyAi_ne_zero_of_deriv_zero h0 (airyAi_airyZero n)
    by_cases hnf : n ≤ f
    · rw [airyWindowProd_at_airyZero_le f uF uSite epsU hn hnf, deriv_airyAiC_ofReal]
      obtain ⟨P, hP, hPe⟩ := airyProdTail_real_pos' hH (u := airyZero n)
        (fun k hk h => airyZero_ne_of_ne hn (by omega) (by omega) h) hpos
      rw [hPe]
      have hden : 0 < ∏ k ∈ (Finset.Icc 1 f).erase n, (airyZero n - airyZero k) ^ 2 :=
        Finset.prod_pos fun k hk => by
          have hk' := Finset.mem_erase.mp hk
          have hk2 := Finset.mem_Icc.mp hk'.2
          have := sub_ne_zero.mpr (airyZero_ne_of_ne hn hk2.1 (Ne.symm hk'.1))
          positivity
      refine ⟨airyAi' (airyZero n) ^ 2 / (∏ k ∈ (Finset.Icc 1 f).erase n,
        (airyZero n - airyZero k) ^ 2) * P, by positivity, ?_⟩
      push_cast
      ring
    · have hfn : f < n := by omega
      rw [airyWindowProd_at_airyZero_gt f uF uSite epsU hfn, deriv_airyAiC_ofReal]
      obtain ⟨P, hP, hPe⟩ := airyProdTailExcept_real_pos' (n := n) hH (u := airyZero n)
        (fun k hk hkn h => airyZero_ne_of_ne hn (by omega) (Ne.symm hkn) h)
        (fun k hk _ => hpos k hk)
      rw [hPe]
      have hden : 0 < ∏ k ∈ Finset.Icc 1 f, (airyZero n - airyZero k) ^ 2 :=
        Finset.prod_pos fun k hk => by
          have hk2 := Finset.mem_Icc.mp hk
          have := sub_ne_zero.mpr (airyZero_ne_of_ne hn hk2.1 (by omega))
          positivity
      have hnum := hpos n hfn
      refine ⟨airyAi' (airyZero n) ^ 2 / (∏ k ∈ Finset.Icc 1 f, (airyZero n - airyZero k) ^ 2) *
        ((airyZero n - uSite n) ^ 2 + epsU n ^ 2) * P, by positivity, ?_⟩
      push_cast
      ring
  · push Not at hz
    have hu : ∀ n : ℕ, 1 ≤ n → (u : ℂ) ≠ (airyZero n : ℂ) := fun n hn h =>
      hz n hn (Complex.ofReal_injective h)
    rw [airyWindowProd_eq_of_ne f uF uSite epsU hu, airyAiC_ofReal]
    obtain ⟨P, hP, hPe⟩ := airyProdTail_real_pos' hH (u := u)
      (fun k hk h => hz k (by omega) h) hpos
    rw [hPe]
    have hAi : airyAi u ≠ 0 := by
      intro h0
      rcases le_or_gt 0 u with hu0 | hu0
      · exact airyAi_ne_zero_of_nonneg hu0 h0
      · obtain ⟨n, hn, hun⟩ := exists_airyZero_eq h0 hu0.le
        exact hz n hn hun
    have hden : 0 < ∏ k ∈ Finset.Icc 1 f, (u - airyZero k) ^ 2 :=
      Finset.prod_pos fun k hk => by
        have hk2 := Finset.mem_Icc.mp hk
        have := sub_ne_zero.mpr (hz k hk2.1)
        positivity
    refine ⟨airyAi u ^ 2 / (∏ k ∈ Finset.Icc 1 f, (u - airyZero k) ^ 2) * P, by positivity, ?_⟩
    push_cast
    ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.window_eq_neg_mul_pos'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_eq_neg_mul_pos'

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
