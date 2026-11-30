module

public import FormalResearch.ModularBootstrap.Rigidity.CardinalPairingDatum

/-!
# Exact signed-cardinal pairings on vague limits of two-zero windows (PM-3A, Steps 3-4)

`paper: CFT/modular_bootstrap/paper/positive_mixtures.tex`, proof of Theorem PM.12 (`pmix:rigidity`) (c), Steps 1-4.

Let `ν` be a locally finite measure carried by `(-∞, B]` satisfying the ideal inequality
`∫ cutoff_{A,B} Re F_δ dν ≤ ∫ F_δ` for every admissible two-zero ideal datum `δ` (`IdealDatum.Adm`): this is what
`idealIneq_of_approx` delivers for a vague limit of design-carrying measures, with `twoZeroIdealApprox`.
With `k_n = airyCardinalR n` (the signed Airy cardinals `Ai(u)/(u - a_{n+1})`):

* `cardinal_sqDiff_pairing` (Step 3): `(k_m - k_n)² ∈ L¹(ν)` and `∫ (k_m - k_n)² dν = ∫ (k_m - k_n)² du (= 2, m ≠ n)`;
* `cardinal_zeroSum_pairing` (Step 4): for finitely supported real `c, d` with `Σ c = Σ d = 0` and
  `f_c = Σ c_i k_i`: `f_c f_d ∈ L¹(ν)` and `∫ f_c f_d dν = Σ c_i d_i`; in particular `∫ f_c² dν = Σ c_i²`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.Special FormalResearch.SignUncertainty
open FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.Upper.Rigidity

lemma mul_airyCardinalR (n : ℕ) (x : ℝ) : x * airyCardinalR n x = airyAi x + airyZ n * airyCardinalR n x := by
  have hm := mul_airyCardinal n (x : ℂ)
  rw [← ofReal_airyCardinalR, airyAiC_ofReal] at hm
  have hm' : (x - airyZ n) * airyCardinalR n x = airyAi x := by exact_mod_cast hm
  linear_combination hm'

/-- `u (k_m - k_n) = a_m k_m - a_n k_n`. -/
lemma mul_cardinal_diff (m n : ℕ) (x : ℝ) :
    x * (airyCardinalR m x - airyCardinalR n x) =
      airyZ m * airyCardinalR m x - airyZ n * airyCardinalR n x := by
  have h1 := mul_airyCardinalR m x
  have h2 := mul_airyCardinalR n x
  linear_combination h1 - h2

lemma integrable_pow_mul_cardPairWeight (m n : ℕ) {j : ℕ} (hj : j ≤ 2) :
    Integrable (fun u => u ^ j * cardPairWeight m n u) := by
  have hg : MemLp (fun u => airyCardinalR m u - airyCardinalR n u) 2 volume :=
    (memLp_airyCardinalR m).sub (memLp_airyCardinalR n)
  have hug : MemLp (fun u => airyZ m * airyCardinalR m u - airyZ n * airyCardinalR n u) 2 volume :=
    ((memLp_airyCardinalR m).const_mul _).sub ((memLp_airyCardinalR n).const_mul _)
  have hx : (fun u : ℝ => u * (airyCardinalR m u - airyCardinalR n u)) =
      fun u => airyZ m * airyCardinalR m u - airyZ n * airyCardinalR n u :=
    funext (mul_cardinal_diff m n)
  have key : Integrable (fun u => u ^ j * ((airyCardinalR m u - airyCardinalR n u) ^ 2)) := by
    interval_cases j
    · refine (hg.integrable_mul hg).congr (Eventually.of_forall fun u => ?_)
      simp [sq]
    · refine (hug.integrable_mul hg).congr (Eventually.of_forall fun u => ?_)
      have := mul_cardinal_diff m n u
      simp only [Pi.mul_apply]; rw [← this]; ring
    · refine (hug.integrable_mul hug).congr (Eventually.of_forall fun u => ?_)
      have := mul_cardinal_diff m n u
      simp only [Pi.mul_apply]; rw [← this]; ring
  have := key.div_const ((airyZ m - airyZ n) ^ 2)
  refine this.congr (Eventually.of_forall fun u => ?_)
  simp only [cardPairWeight]; ring

/-- **Step 3** (PM.12(c), `pmix:rigidity`): pairing of the squared difference of two signed cardinals.
Hypothesis: `ν` locally finite, carried by `(-∞, B]`, and satisfying the ideal inequality for every admissible
two-zero ideal datum (delivered by `idealIneq_of_approx` + `twoZeroIdealApprox`). For `m ≠ n` the common value is `2`
(orthonormality), not stated here. -/
theorem cardinal_sqDiff_pairing {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {B : ℝ}
    (hB : ν (Ioi B) = 0)
    (hI : ∀ δ : IdealDatum, δ.Adm → IdealIneq ν B δ.win δ.q (∫ u, δ.win u)) (m n : ℕ) :
    Integrable (fun u => (airyCardinalR m u - airyCardinalR n u) ^ 2) ν ∧
      ∫ u, (airyCardinalR m u - airyCardinalR n u) ^ 2 ∂ν =
        ∫ u, (airyCardinalR m u - airyCardinalR n u) ^ 2 := by
  by_cases hmn : m = n
  · subst hmn; simp
  have hF := pairingFamily_cardPairWeight hI hmn
  have hP := continuous_cardPairWeight m n
  have hP0 := cardPairWeight_nonneg m n
  have hn0 := integrable_pow_mul_of_pairingFamily hB hP hP0 hF (j := 0) (by norm_num)
  have hpair := (pairing_eq_of_pairingFamily hB hP hP0 hF
    (fun j hj => integrable_pow_mul_cardPairWeight m n hj)).1
  have hΔ : (airyZ m - airyZ n) ^ 2 ≠ 0 := pow_ne_zero 2 (airyZ_ne hmn)
  have hrepr : (fun u => (airyCardinalR m u - airyCardinalR n u) ^ 2) =
      fun u => (airyZ m - airyZ n) ^ 2 * cardPairWeight m n u := by
    funext u; simp only [cardPairWeight]; rw [mul_div_assoc']; exact (mul_div_cancel_left₀ _ hΔ).symm
  rw [hrepr]
  refine ⟨by simpa using hn0.const_mul ((airyZ m - airyZ n) ^ 2), ?_⟩
  rw [integral_const_mul, integral_const_mul, hpair]


lemma integrable_sq_cardinal_diff (m n : ℕ) :
    Integrable (fun u => (airyCardinalR m u - airyCardinalR n u) ^ 2) := by
  have hg : MemLp (fun u => airyCardinalR m u - airyCardinalR n u) 2 volume :=
    (memLp_airyCardinalR m).sub (memLp_airyCardinalR n)
  refine (hg.integrable_mul hg).congr (Eventually.of_forall fun u => ?_)
  simp [sq]

/-- The finite cardinal combination `f_c = Σ_{i ∈ s} c_i k_i`. -/
noncomputable def cardComb (s : Finset ℕ) (c : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ i ∈ s, c i * airyCardinalR i u

lemma cardComb_mul_cardComb (s : Finset ℕ) (c d : ℕ → ℝ) (hc : ∑ i ∈ s, c i = 0)
    (hd : ∑ i ∈ s, d i = 0) (u : ℝ) :
    cardComb s c u * cardComb s d u = ∑ i ∈ s, ∑ j ∈ s, c i * d j *
      ((airyCardinalR i u - airyCardinalR 0 u) * (airyCardinalR j u - airyCardinalR 0 u)) := by
  have hz : ∀ e : ℕ → ℝ, ∑ i ∈ s, e i = 0 → cardComb s e u =
      ∑ i ∈ s, e i * (airyCardinalR i u - airyCardinalR 0 u) := fun e he => by
    simp only [cardComb, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, he, zero_mul, sub_zero]
  rw [hz c hc, hz d hd, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Pairing of the anchored differences `φ_i = k_i - k_0`. -/
lemma anchored_pairing {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {B : ℝ} (hB : ν (Ioi B) = 0)
    (hI : ∀ δ : IdealDatum, δ.Adm → IdealIneq ν B δ.win δ.q (∫ u, δ.win u)) (i j : ℕ) :
    Integrable (fun u => (airyCardinalR i u - airyCardinalR 0 u) * (airyCardinalR j u - airyCardinalR 0 u)) ν ∧
    ∫ u, (airyCardinalR i u - airyCardinalR 0 u) * (airyCardinalR j u - airyCardinalR 0 u) ∂ν =
      ∫ u, (airyCardinalR i u - airyCardinalR 0 u) * (airyCardinalR j u - airyCardinalR 0 u) := by
  obtain ⟨a1, a2⟩ := cardinal_sqDiff_pairing hB hI i 0
  obtain ⟨b1, b2⟩ := cardinal_sqDiff_pairing hB hI j 0
  obtain ⟨c1, c2⟩ := cardinal_sqDiff_pairing hB hI i j
  have a1v := integrable_sq_cardinal_diff i 0
  have b1v := integrable_sq_cardinal_diff j 0
  have c1v := integrable_sq_cardinal_diff i j
  have hrepr : (fun u => (airyCardinalR i u - airyCardinalR 0 u) * (airyCardinalR j u - airyCardinalR 0 u)) =
      fun u => (1 / 2 : ℝ) * (((airyCardinalR i u - airyCardinalR 0 u) ^ 2 +
        (airyCardinalR j u - airyCardinalR 0 u) ^ 2) - (airyCardinalR i u - airyCardinalR j u) ^ 2) := by
    funext u; ring
  rw [hrepr]
  refine ⟨((a1.add b1).sub c1).const_mul _, ?_⟩
  have e1 := integral_sub (a1.add b1) c1
  have e2 := integral_sub (a1v.add b1v) c1v
  have e3 := integral_add a1 b1
  have e4 := integral_add a1v b1v
  simp only [Pi.add_apply] at e1 e2 e3 e4
  rw [integral_const_mul, integral_const_mul, e1, e2, e3, e4, a2, b2, c2]

/-- Linearity of the bilinear double sum. -/
lemma integral_double_sum {m : Measure ℝ} (s : Finset ℕ) (c d : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
    (hE : ∀ i j, Integrable (E i j) m) :
    Integrable (fun u => ∑ i ∈ s, ∑ j ∈ s, c i * d j * E i j u) m ∧
    ∫ u, ∑ i ∈ s, ∑ j ∈ s, c i * d j * E i j u ∂m = ∑ i ∈ s, ∑ j ∈ s, c i * d j * ∫ u, E i j u ∂m := by
  have h1 : ∀ i ∈ s, Integrable (fun u => ∑ j ∈ s, c i * d j * E i j u) m := fun i _ =>
    integrable_finsetSum _ fun j _ => (hE i j).const_mul _
  refine ⟨integrable_finsetSum _ h1, ?_⟩
  rw [integral_finsetSum _ h1]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ fun j _ => (hE i j).const_mul _]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

/-- **Step 4** (polarisation with anchor `k_0`): for finitely supported zero-sum real coefficients,
`f_c f_d ∈ L¹(ν)` and `∫ f_c f_d dν = ∫ f_c f_d du = Σ c_i d_i`. -/
theorem cardinal_zeroSum_pairing {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {B : ℝ}
    (hB : ν (Ioi B) = 0)
    (hI : ∀ δ : IdealDatum, δ.Adm → IdealIneq ν B δ.win δ.q (∫ u, δ.win u))
    (s : Finset ℕ) (c d : ℕ → ℝ) (hc : ∑ i ∈ s, c i = 0) (hd : ∑ i ∈ s, d i = 0) :
    Integrable (fun u => cardComb s c u * cardComb s d u) ν ∧
      ∫ u, cardComb s c u * cardComb s d u ∂ν = ∑ i ∈ s, c i * d i := by
  have hrepr := fun u => cardComb_mul_cardComb s c d hc hd u
  have hφν : ∀ i j, Integrable (fun u => (airyCardinalR i u - airyCardinalR 0 u) *
      (airyCardinalR j u - airyCardinalR 0 u)) ν := fun i j => (anchored_pairing hB hI i j).1
  have hφv : ∀ i j, Integrable (fun u => (airyCardinalR i u - airyCardinalR 0 u) *
      (airyCardinalR j u - airyCardinalR 0 u)) := fun i j => by
    have hg : ∀ i, MemLp (fun u => airyCardinalR i u - airyCardinalR 0 u) 2 volume := fun i =>
      (memLp_airyCardinalR i).sub (memLp_airyCardinalR 0)
    exact (hg i).integrable_mul (hg j)
  obtain ⟨hint, hval⟩ := integral_double_sum (m := ν) s c d _ hφν
  obtain ⟨_, hvol⟩ := integral_double_sum (m := volume) s c d _ hφv
  simp_rw [hrepr]
  refine ⟨hint, ?_⟩
  rw [hval]
  have hk : ∀ i j, Integrable (fun u => airyCardinalR i u * airyCardinalR j u) := integrable_airyCardinalR_mul
  have hvol2 : ∫ u, ∑ i ∈ s, ∑ j ∈ s, c i * d j * (airyCardinalR i u * airyCardinalR j u) =
      ∑ i ∈ s, c i * d i := by
    rw [(integral_double_sum (m := volume) s c d _ hk).2]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp_rw [integral_airyCardinalR_mul, mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_eq, hi]
  rw [← hvol2]
  have hfun : ∀ u, ∑ i ∈ s, ∑ j ∈ s, c i * d j * (airyCardinalR i u * airyCardinalR j u) =
      cardComb s c u * cardComb s d u := fun u => by
    simp only [cardComb, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hfun' : ∫ u, ∑ i ∈ s, ∑ j ∈ s, c i * d j * (airyCardinalR i u * airyCardinalR j u) =
      ∫ u, ∑ i ∈ s, ∑ j ∈ s, c i * d j *
        ((airyCardinalR i u - airyCardinalR 0 u) * (airyCardinalR j u - airyCardinalR 0 u)) := by
    simp_rw [hfun, hrepr]
  rw [hfun', hvol]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [(anchored_pairing hB hI i j).2]


/-- info: 'FormalResearch.ModularBootstrap.Rigidity.cardinal_sqDiff_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cardinal_sqDiff_pairing

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.cardinal_zeroSum_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cardinal_zeroSum_pairing

end FormalResearch.ModularBootstrap.Rigidity
