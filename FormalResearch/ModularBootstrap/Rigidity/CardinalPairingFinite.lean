module

public import FormalResearch.ModularBootstrap.Rigidity.CardinalPairingSeries

/-!
# Finite cardinal combinations: exact pairings, weighted and unweighted (PM-3A)

`paper: positive_mixtures.tex`, proof of Theorem PM.12 (`pmix:rigidity`) (c), Step 4 and the weighted analogue.

For `ν` as in `CardinalPairing` (locally finite, carried by `(-∞, B]`, ideal inequality for every admissible
two-zero datum), `f_c = Σ_{i∈s} c_i k_i` (`cardComb`):

* `cardinal_single_pairing`: `∫ k_i k_j dν = δ_ij` (the ordinary pairing at the unit vectors);
* `cardComb_pairing`: `∫ f_e f_c dν = Σ_{i∈s} e_i c_i` for *all* finitely supported `e, c` (no zero-sum condition);
* `finite_weighted_pairing`: for `Σ c_i = 0`, `u f_c = Σ a_i c_i k_i` (`mul_airyCardinalR`) and hence
  `∫ (B - u) f_c² dν = Σ_{i∈s} (B - a_i) c_i²`, with `a_i = airyZ i`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Finset

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.Special FormalResearch.SignUncertainty
open FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.Upper.Rigidity

lemma airyCardinalSeriesR_single (i : ℕ) (u : ℝ) :
    airyCardinalSeriesR (lp.single 2 i (1 : ℝ)) u = airyCardinalR i u := by
  classical
  refine (airyCardinalSeriesR_hasSum (lp.single 2 i (1 : ℝ)) u).unique ?_
  have := hasSum_ite_eq i (airyCardinalR i u)
  refine this.congr_fun fun n => ?_
  simp only [lp.coeFn_single, Pi.single_apply]
  split_ifs with h
  · subst h; simp
  · simp

/-- The ordinary pairing at unit vectors: `∫ k_i k_j dν = δ_ij`. -/
lemma cardinal_single_pairing {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {B : ℝ} (hB : ν (Ioi B) = 0)
    (hI : ∀ δ : IdealDatum, δ.Adm → IdealIneq ν B δ.win δ.q (∫ u, δ.win u)) (i j : ℕ) :
    Integrable (fun u => airyCardinalR i u * airyCardinalR j u) ν ∧
      ∫ u, airyCardinalR i u * airyCardinalR j u ∂ν = if i = j then 1 else 0 := by
  classical
  have h := cardinal_series_pairing hB hI (lp.single 2 i (1 : ℝ)) (lp.single 2 j (1 : ℝ))
  simp only [airyCardinalSeriesR_single] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [lp.inner_single_left]
  simp [Pi.single_apply]

/-- **Finite exact pairing** (no zero-sum condition): `∫ f_e f_c dν = Σ_{i∈s} e_i c_i`. -/
theorem cardComb_pairing {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {B : ℝ} (hB : ν (Ioi B) = 0)
    (hI : ∀ δ : IdealDatum, δ.Adm → IdealIneq ν B δ.win δ.q (∫ u, δ.win u))
    (s : Finset ℕ) (e c : ℕ → ℝ) :
    Integrable (fun u => cardComb s e u * cardComb s c u) ν ∧
      ∫ u, cardComb s e u * cardComb s c u ∂ν = ∑ i ∈ s, e i * c i := by
  classical
  have hfun : ∀ u, cardComb s e u * cardComb s c u =
      ∑ i ∈ s, ∑ j ∈ s, e i * c j * (airyCardinalR i u * airyCardinalR j u) := fun u => by
    simp only [cardComb, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hfun]
  obtain ⟨hint, hval⟩ := integral_double_sum (m := ν) s e c _ fun i j => (cardinal_single_pairing hB hI i j).1
  refine ⟨hint, ?_⟩
  rw [hval]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp_rw [(cardinal_single_pairing hB hI i _).2]
  simp [hi]

/-- For a zero-sum finite coefficient family, `u f_c = f_{a c}` with `a_i = airyZ i`. -/
lemma mul_cardComb_zeroSum (s : Finset ℕ) (c : ℕ → ℝ) (hc : ∑ i ∈ s, c i = 0) (u : ℝ) :
    u * cardComb s c u = cardComb s (fun i => airyZ i * c i) u := by
  have h : ∀ i, u * (c i * airyCardinalR i u) = c i * airyAi u + airyZ i * c i * airyCardinalR i u :=
    fun i => by have := mul_airyCardinalR i u; linear_combination c i * this
  calc u * cardComb s c u = ∑ i ∈ s, u * (c i * airyCardinalR i u) := by
        simp only [cardComb, Finset.mul_sum]
    _ = ∑ i ∈ s, (c i * airyAi u + airyZ i * c i * airyCardinalR i u) := Finset.sum_congr rfl fun i _ => h i
    _ = (∑ i ∈ s, c i) * airyAi u + cardComb s (fun i => airyZ i * c i) u := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]; rfl
    _ = _ := by rw [hc, zero_mul, zero_add]

/-- **Finite weighted exactness**: for finitely supported `c` with `Σ c_i = 0`,
`(B - u) f_c² ∈ L¹(ν)` and `∫ (B - u) f_c² dν = Σ (B - a_i) c_i²`. -/
theorem finite_weighted_pairing {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {B₀ : ℝ} (hB : ν (Ioi B₀) = 0)
    (hI : ∀ δ : IdealDatum, δ.Adm → IdealIneq ν B₀ δ.win δ.q (∫ u, δ.win u))
    (B : ℝ) (s : Finset ℕ) (c : ℕ → ℝ) (hc : ∑ i ∈ s, c i = 0) :
    Integrable (fun u => (B - u) * cardComb s c u ^ 2) ν ∧
      ∫ u, (B - u) * cardComb s c u ^ 2 ∂ν = ∑ i ∈ s, (B - airyZ i) * c i ^ 2 := by
  obtain ⟨h1, v1⟩ := cardComb_pairing hB hI s c c
  obtain ⟨h2, v2⟩ := cardComb_pairing hB hI s (fun i => airyZ i * c i) c
  have e : (fun u => (B - u) * cardComb s c u ^ 2) = fun u =>
      B * (cardComb s c u * cardComb s c u) - cardComb s (fun i => airyZ i * c i) u * cardComb s c u := by
    funext u
    have := mul_cardComb_zeroSum s c hc u
    rw [← this]; ring
  rw [e]
  refine ⟨(h1.const_mul B).sub h2, ?_⟩
  rw [integral_sub (h1.const_mul B) h2, integral_const_mul, v1, v2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.finite_weighted_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_weighted_pairing

end FormalResearch.ModularBootstrap.Rigidity
