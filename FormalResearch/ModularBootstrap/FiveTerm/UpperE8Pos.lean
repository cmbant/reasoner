module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates
public import FormalResearch.ModularBootstrap.Upper.Window.AiryProdPositive

/-!
# FIVE-U package E8, part 1: the tail hypothesis and the sign of the node values `Π_n(0)`

* `wtip_tail_hyp`: for every `P, c` the tapered sites `uSite` and widths `epsU` satisfy Paper I's
  `AiryProdTailHypothesis 1` (the sites differ from the WKB sites `uWKB` only for the finitely many `k ≤ 2 N_split`, and
  `ε_k = 0` beyond).  The constant depends on `P, c`: it is used for qualitative statements only.
* `airyProdTailExcept_real_nonneg`: at a real point, the product omitting the index `n` is a real number `≥ 0`
  (the widths `ε_k = 0` for `k > 2 N_split` rule out the strict positivity of `airyProdTailExcept_real_pos`).
* `pi0_nonneg` (the clause `Π_n(0) ≥ 0` of `E8`, `cts:Wtip-vac`).

Class: proved.
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Window
  FormalResearch.Special

/-- The tail hypothesis for the tapered window data (qualitative: the constant depends on `P, c`). -/
theorem wtip_tail_hyp (P : UpperParams) (c : ℝ) :
    AiryProdTailHypothesis 1 (uSite P.toCutoffParams c) (epsU P c) := by
  set N2 : ℕ := 2 * Nsplit P.toCutoffParams c with hN2
  set A : ℕ → ℝ := fun k => |uSite P.toCutoffParams c k - uWKB k| * (k : ℝ) ^ (4 / 3 : ℝ) +
    |epsU P c k| * (k : ℝ) ^ (1 / 3 : ℝ) with hA
  have hA0 : ∀ k, 0 ≤ A k := fun k => by simp only [hA]; positivity
  set C : ℝ := 1 + ∑ k ∈ Finset.Icc 1 N2, A k with hC
  have hS0 : 0 ≤ ∑ k ∈ Finset.Icc 1 N2, A k := Finset.sum_nonneg fun k _ => hA0 k
  refine ⟨C, by linarith, fun k hk => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  by_cases hkN : k ≤ N2
  · have hAk : A k ≤ ∑ j ∈ Finset.Icc 1 N2, A j :=
      Finset.single_le_sum (f := A) (fun j _ => hA0 j) (Finset.mem_Icc.mpr ⟨by omega, hkN⟩)
    have h43 : (0 : ℝ) < (k : ℝ) ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hk0 _
    have h13 : (0 : ℝ) < (k : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hk0 _
    have e43 : (k : ℝ) ^ (4 / 3 : ℝ) * (k : ℝ) ^ (-(4 / 3) : ℝ) = 1 := by
      rw [← Real.rpow_add hk0]; norm_num
    have e13 : (k : ℝ) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (-(1 / 3) : ℝ) = 1 := by
      rw [← Real.rpow_add hk0]; norm_num
    have n43 : 0 < (k : ℝ) ^ (-(4 / 3) : ℝ) := Real.rpow_pos_of_pos hk0 _
    have n13 : 0 < (k : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hk0 _
    have t1 : 0 ≤ |uSite P.toCutoffParams c k - uWKB k| * (k : ℝ) ^ (4 / 3 : ℝ) := by positivity
    have t2 : 0 ≤ |epsU P c k| * (k : ℝ) ^ (1 / 3 : ℝ) := by positivity
    constructor
    · have : |uSite P.toCutoffParams c k - uWKB k| =
          (|uSite P.toCutoffParams c k - uWKB k| * (k : ℝ) ^ (4 / 3 : ℝ)) * (k : ℝ) ^ (-(4 / 3) : ℝ) := by
        rw [mul_assoc, e43, mul_one]
      rw [this]
      have : |uSite P.toCutoffParams c k - uWKB k| * (k : ℝ) ^ (4 / 3 : ℝ) ≤ C := by
        simp only [hA] at hAk; linarith only [hAk, t2, hC]
      exact mul_le_mul_of_nonneg_right this n43.le
    · have : |epsU P c k| = (|epsU P c k| * (k : ℝ) ^ (1 / 3 : ℝ)) * (k : ℝ) ^ (-(1 / 3) : ℝ) := by
        rw [mul_assoc, e13, mul_one]
      rw [this]
      have : |epsU P c k| * (k : ℝ) ^ (1 / 3 : ℝ) ≤ C := by
        simp only [hA] at hAk; linarith only [hAk, t1, hC]
      exact mul_le_mul_of_nonneg_right this n13.le
  · have hk2 : ¬ k ≤ Nsplit P.toCutoffParams c := by omega
    have hk3 : ¬ k ≤ 2 * Nsplit P.toCutoffParams c := hkN
    have e1 : uSite P.toCutoffParams c k = uWKB k := by simp only [uSite, hk2, hk3, ite_false]
    have e2 : epsU P c k = 0 := by simp only [epsU, hk3, and_false, ite_false]
    rw [e1, e2, sub_self, abs_zero]
    have hp : 0 ≤ (k : ℝ) ^ (-(4 / 3) : ℝ) := by positivity
    have hp' : 0 ≤ (k : ℝ) ^ (-(1 / 3) : ℝ) := by positivity
    have hC0 : 0 ≤ C := by linarith
    exact ⟨mul_nonneg hC0 hp, mul_nonneg hC0 hp'⟩

/-- A `HasProd` of nonnegative real numbers (viewed in `ℂ`) has a nonnegative real value. -/
lemma hasProd_real_nonneg {p : ℕ → ℝ} {a : ℂ} (hp : ∀ m, 0 ≤ p m)
    (h : HasProd (fun m => ((p m : ℝ) : ℂ)) a) : ∃ P : ℝ, 0 ≤ P ∧ a = (P : ℂ) := by
  have hcl : IsClosed {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} :=
    (isClosed_eq Complex.continuous_im continuous_const).inter (isClosed_le continuous_const Complex.continuous_re)
  have hmem : a ∈ {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} := by
    refine hcl.mem_of_tendsto h (Eventually.of_forall fun s => ?_)
    have : ∏ b ∈ s, ((p b : ℝ) : ℂ) = ((∏ b ∈ s, p b : ℝ) : ℂ) := by push_cast; rfl
    rw [this]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact Finset.prod_nonneg fun b _ => hp b⟩
  refine ⟨a.re, hmem.2, ?_⟩
  exact Complex.ext (by simp) (by simpa using hmem.1)

/-- A `HasProd` of window factors (with skipped indices) at a real point has a nonnegative real value (no hypothesis
on the widths). -/
lemma hasProd_skip_real_nonneg {f : ℕ} {uSite epsU : ℕ → ℝ} {u : ℝ} (skip : ℕ → Prop) [DecidablePred skip]
    {Pc : ℂ}
    (hP : HasProd (fun m : ℕ => if skip (f + 1 + m) then (1 : ℂ) else
      airyProdFactor uSite epsU (f + 1 + m) (u : ℂ)) Pc) :
    ∃ P : ℝ, 0 ≤ P ∧ Pc = (P : ℂ) := by
  set p : ℕ → ℝ := fun m => if skip (f + 1 + m) then (1 : ℝ) else
    ((u - uSite (f + 1 + m)) ^ 2 + epsU (f + 1 + m) ^ 2) / (u - airyZero (f + 1 + m)) ^ 2 with hpdef
  have hp : ∀ m, 0 ≤ p m := by
    intro m
    by_cases hs : skip (f + 1 + m)
    · simp only [hpdef, hs, ↓reduceIte, zero_le_one]
    · simp only [hpdef, hs, ↓reduceIte]; positivity
  refine hasProd_real_nonneg hp ?_
  have hfun : (fun m : ℕ => ((p m : ℝ) : ℂ)) = fun m : ℕ => if skip (f + 1 + m) then (1 : ℂ) else
      airyProdFactor uSite epsU (f + 1 + m) (u : ℂ) := by
    funext m
    by_cases hs : skip (f + 1 + m)
    · simp [hpdef, hs]
    · simp [hpdef, hs, airyProdFactor_ofReal]
  rw [hfun]
  exact hP

/-- At a real point avoiding the other Airy zeros, the tail omitting `n` is a real number `≥ 0`. -/
lemma airyProdTailExcept_real_nonneg {f n : ℕ} {uSite epsU : ℕ → ℝ}
    (hH : AiryProdTailHypothesis f uSite epsU) {u : ℝ}
    (hne : ∀ k : ℕ, f < k → k ≠ n → u ≠ airyZero k) :
    ∃ P : ℝ, 0 ≤ P ∧ airyProdTailExcept f n uSite epsU (u : ℂ) = (P : ℂ) := by
  have hne' : ∀ k : ℕ, f < k → k ≠ n → (u : ℂ) ≠ (airyZero k : ℂ) := fun k hk hkn h =>
    hne k hk hkn (Complex.ofReal_injective h)
  exact hasProd_skip_real_nonneg (fun k => k = n) (hasProd_airyProdTailExcept (n := n) hH hne')

/-- **`E8`, the clause `Π_n(0) ≥ 0`** (`cts:Wtip-vac`): for every `n ≥ 2`, `Π_n(0) = W_D^tip(a_n; 0)/Ai'(a_n)^2 ≥ 0`
(here for all `P, c`).  Class: proved. -/
theorem pi0_nonneg (P : UpperParams) (c : ℝ) (n : ℕ) (hn : 2 ≤ n) : 0 ≤ Pi0 P c n := by
  have hn1 : 1 ≤ n := by omega
  have hH := wtip_tail_hyp P c
  obtain ⟨T, hT0, hT⟩ := airyProdTailExcept_real_nonneg (f := 1) (n := n) hH (u := airyZero n)
    (fun k hk hkn h => airyZero_ne_of_ne hn1 (by omega) (Ne.symm hkn) h)
  have hgt : airyWindowProd 1 (airyZero 1 - 0) (uSite P.toCutoffParams c) (epsU P c) (airyZero n : ℂ) =
      ((-(airyAi' (airyZero n)) ^ 2 * (airyZero n - (airyZero 1 - 0)) /
        ((airyZero n - airyZero 1) ^ 2) *
        (((airyZero n - uSite P.toCutoffParams c n) ^ 2 + epsU P c n ^ 2)) * T : ℝ) : ℂ) := by
    have := airyWindowProd_at_airyZero_gt 1 (airyZero 1 - 0) (uSite P.toCutoffParams c) (epsU P c)
      (n := n) (by omega)
    rw [this, hT, deriv_airyAiC_ofReal]
    simp only [Finset.Icc_self, Finset.prod_singleton]
    push_cast
    ring
  have hW : Wtip P c 0 (airyZero n : ℂ) = ((-(airyAi' (airyZero n)) ^ 2 *
      (airyZero n - (airyZero 1 - 0)) / ((airyZero n - airyZero 1) ^ 2) *
      (((airyZero n - uSite P.toCutoffParams c n) ^ 2 + epsU P c n ^ 2)) * T : ℝ) : ℂ) := by
    unfold Wtip
    simpa using hgt
  unfold Pi0
  rw [hW, Complex.ofReal_re]
  have hlt : airyZero n - airyZero 1 < 0 := by
    have := airyZero_lt_of_lt (n := 1) (m := n) le_rfl (by omega)
    linarith
  have hsq : 0 < (airyZero n - airyZero 1) ^ 2 := by nlinarith only [hlt]
  have hnum : 0 ≤ (-(airyAi' (airyZero n)) ^ 2) * (airyZero n - (airyZero 1 - 0)) := by
    have : (airyZero n - (airyZero 1 - 0)) < 0 := by linarith
    nlinarith only [sq_nonneg (airyAi' (airyZero n)), this]
  apply div_nonneg _ (sq_nonneg _)
  have h2 : 0 ≤ ((airyZero n - uSite P.toCutoffParams c n) ^ 2 + epsU P c n ^ 2) := by positivity
  have h3 : 0 ≤ (-(airyAi' (airyZero n)) ^ 2 * (airyZero n - (airyZero 1 - 0)) /
      ((airyZero n - airyZero 1) ^ 2)) := div_nonneg hnum hsq.le
  exact mul_nonneg (mul_nonneg h3 h2) hT0

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.pi0_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pi0_nonneg

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
