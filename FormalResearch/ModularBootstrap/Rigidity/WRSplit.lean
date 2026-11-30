module

public import FormalResearch.ModularBootstrap.Rigidity.CardinalPairingProduct
public import FormalResearch.ModularBootstrap.Rigidity.WRFactor

/-!
# Exactness of a split test function `ℓ f g` (PM-3A, WR factors)

`paper: positive_mixtures.tex`, proof of Theorem PM.12 (`pmix:rigidity`) (c), Steps 3-4;
`recalled_paper1.tex`, Lemma WR (`sr:WR`).

`wr_split_exact`: let `G ∈ InAiryClass`, `N` entire and real, `G ∏_S (z - t) = ε N²` (`|ε| = 1`).  Let `W₂, A, A'` be
pairwise disjoint finite sets of zeros of `N`, `a, b` polynomially bounded entire real functions, `ℓ(x) = α x + β`,
and `T` an entire function, real on `ℝ`, with

  `T(x) · ∏_{W₂}(x - w)² · ∏_{A ∪ A'}(x - t) = ℓ(x) a(x) b(x) N(x)²`   for `x` off a finite set.

Then `T = ℓ · f g` on `ℝ` with `f = a N / ∏_{W₂ ∪ A}`, `g = b N / ∏_{W₂ ∪ A'}` entire (`exists_wr_factor`), and,
provided the degree budgets `|S| + 2 deg a (+1 if α ≠ 0) ≤ 2 |W₂ ∪ A|` and the same for `b, A'` hold,
`f², g²` (and `z f², z g²` if `α ≠ 0`) lie in the Airy class, so that `Re T ∈ L¹(ν)` and
`∫ Re T dν = ∫ Re T du` (`product_exactness`, `product_exactness_weighted`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.Special FormalResearch.SignUncertainty
open FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.Upper.Rigidity

lemma at47_pr_union_of_disjoint {A B : Finset ℝ} (h : Disjoint A B) (z : ℂ) :
    at47_pr (A ∪ B) z = at47_pr A z * at47_pr B z := by
  unfold at47_pr; exact Finset.prod_union h

/-- **Exactness of a split test function** (see the module docstring). -/
theorem wr_split_exact {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {B₀ : ℝ} (hB₀ : ν (Ioi B₀) = 0)
    (hI : ∀ δ : IdealDatum, δ.Adm → IdealIneq ν B₀ δ.win δ.q (∫ u, δ.win u))
    {G N T : ℂ → ℂ} (hG : InAiryClass G) (hNd : Differentiable ℂ N)
    (hNr : ∀ x : ℝ, (N (x : ℂ)).im = 0) {S : Finset ℝ} {ε : ℝ} (hε : |ε| = 1)
    (hGN : ∀ z : ℂ, G z * at47_pr S z = (ε : ℂ) * N z ^ 2)
    (W₂ A A' : Finset ℝ) (hWA : Disjoint W₂ A) (hWA' : Disjoint W₂ A') (hAA' : Disjoint A A')
    (hnodes : ∀ t ∈ W₂ ∪ (A ∪ A'), N (t : ℂ) = 0)
    {a b : ℂ → ℂ} (had : Differentiable ℂ a) (har : ∀ x : ℝ, (a (x : ℂ)).im = 0)
    (hbd : Differentiable ℂ b) (hbr : ∀ x : ℝ, (b (x : ℂ)).im = 0)
    {da db : ℕ} {Ca Cb : ℝ} (hab : ∀ z : ℂ, ‖a z‖ ≤ Ca * (1 + ‖z‖) ^ da)
    (hbb : ∀ z : ℂ, ‖b z‖ ≤ Cb * (1 + ‖z‖) ^ db) (α β : ℝ)
    (hTd : Differentiable ℂ T) (E : Finset ℝ)
    (hT : ∀ x : ℝ, x ∉ E → T (x : ℂ) * (at47_pr W₂ (x : ℂ) ^ 2 * at47_pr (A ∪ A') (x : ℂ)) =
      ((α : ℂ) * x + β) * (a (x : ℂ) * b (x : ℂ)) * N (x : ℂ) ^ 2)
    (hcf : S.card + 2 * da + (if α = 0 then 0 else 1) ≤ 2 * (W₂.card + A.card))
    (hcg : S.card + 2 * db + (if α = 0 then 0 else 1) ≤ 2 * (W₂.card + A'.card)) :
    Integrable (fun x : ℝ => (T (x : ℂ)).re) ν ∧
      ∫ x : ℝ, (T (x : ℂ)).re ∂ν = ∫ x : ℝ, (T (x : ℂ)).re := by
  classical
  have hJf : ∀ t ∈ W₂ ∪ A, N (t : ℂ) = 0 := fun t ht => hnodes t (by
    rcases Finset.mem_union.1 ht with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have hJg : ∀ t ∈ W₂ ∪ A', N (t : ℂ) = 0 := fun t ht => hnodes t (by
    rcases Finset.mem_union.1 ht with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ h))
  obtain ⟨f, hfd, hfe, hfr, hf2, hf3⟩ := exists_wr_factor hG hNd hNr hε hGN (W₂ ∪ A) hJf had har hab
  obtain ⟨g, hgd, hge, hgr, hg2, hg3⟩ := exists_wr_factor hG hNd hNr hε hGN (W₂ ∪ A') hJg hbd hbr hbb
  have cardf : (W₂ ∪ A).card = W₂.card + A.card := Finset.card_union_of_disjoint hWA
  have cardg : (W₂ ∪ A').card = W₂.card + A'.card := Finset.card_union_of_disjoint hWA'
  -- the identity `T = ℓ f g` on `ℝ`
  have hTfg : ∀ x : ℝ, T (x : ℂ) = ((α : ℂ) * x + β) * (f (x : ℂ) * g (x : ℂ)) := by
    have hcont : Continuous (fun x : ℝ => T (x : ℂ)) := hTd.continuous.comp Complex.continuous_ofReal
    have hcont2 : Continuous (fun x : ℝ => ((α : ℂ) * x + β) * (f (x : ℂ) * g (x : ℂ))) :=
      ((continuous_const.mul Complex.continuous_ofReal).add continuous_const).mul
        ((hfd.continuous.comp Complex.continuous_ofReal).mul (hgd.continuous.comp Complex.continuous_ofReal))
    have hdense : Dense ({y : ℝ | y ∉ E ∪ (W₂ ∪ (A ∪ A'))}) :=
      ((E ∪ (W₂ ∪ (A ∪ A'))).finite_toSet.countable).dense_compl ℝ
    refine fun x => congrFun (Continuous.ext_on hdense hcont hcont2 fun y hy => ?_) x
    simp only [Finset.mem_union, not_or] at hy
    obtain ⟨hyE, hyW, hyA, hyA'⟩ := hy
    have hpW : at47_pr W₂ (y : ℂ) ≠ 0 := at47_pr_ne_zero hyW
    have hpA : at47_pr A (y : ℂ) ≠ 0 := at47_pr_ne_zero hyA
    have hpA' : at47_pr A' (y : ℂ) ≠ 0 := at47_pr_ne_zero hyA'
    have hP : at47_pr W₂ (y : ℂ) ^ 2 * at47_pr (A ∪ A') (y : ℂ) ≠ 0 := by
      rw [at47_pr_union_of_disjoint hAA']
      exact mul_ne_zero (pow_ne_zero 2 hpW) (mul_ne_zero hpA hpA')
    have hfg : f (y : ℂ) * g (y : ℂ) * (at47_pr W₂ (y : ℂ) ^ 2 * at47_pr (A ∪ A') (y : ℂ)) =
        a (y : ℂ) * b (y : ℂ) * N (y : ℂ) ^ 2 := by
      have h1 := hfe (y : ℂ)
      have h2 := hge (y : ℂ)
      rw [at47_pr_union_of_disjoint hWA] at h1
      rw [at47_pr_union_of_disjoint hWA'] at h2
      rw [at47_pr_union_of_disjoint hAA']
      calc f (y : ℂ) * g (y : ℂ) * (at47_pr W₂ (y : ℂ) ^ 2 * (at47_pr A (y : ℂ) * at47_pr A' (y : ℂ)))
          = (f (y : ℂ) * (at47_pr W₂ (y : ℂ) * at47_pr A (y : ℂ))) *
              (g (y : ℂ) * (at47_pr W₂ (y : ℂ) * at47_pr A' (y : ℂ))) := by ring
        _ = (a (y : ℂ) * N (y : ℂ)) * (b (y : ℂ) * N (y : ℂ)) := by rw [h1, h2]
        _ = a (y : ℂ) * b (y : ℂ) * N (y : ℂ) ^ 2 := by ring
    refine mul_right_cancel₀ hP ?_
    rw [hT y hyE]
    calc ((α : ℂ) * y + β) * (a (y : ℂ) * b (y : ℂ)) * N (y : ℂ) ^ 2
        = ((α : ℂ) * y + β) * (a (y : ℂ) * b (y : ℂ) * N (y : ℂ) ^ 2) := by ring
      _ = ((α : ℂ) * y + β) * (f (y : ℂ) * g (y : ℂ) *
            (at47_pr W₂ (y : ℂ) ^ 2 * at47_pr (A ∪ A') (y : ℂ))) := by rw [hfg]
      _ = _ := by ring
  -- real parts
  have hre : ∀ x : ℝ, (T (x : ℂ)).re = (α * x + β) * ((f (x : ℂ)).re * (g (x : ℂ)).re) := by
    intro x
    rw [hTfg x]
    have hf' : f (x : ℂ) = (((f (x : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl (hfr x)
    have hg' : g (x : ℂ) = (((g (x : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl (hgr x)
    rw [hf', hg']
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
  have hf2' : InAiryClass (fun z => f z ^ 2) := hf2 (by
    rw [cardf]; split_ifs at hcf <;> omega)
  have hg2' : InAiryClass (fun z => g z ^ 2) := hg2 (by
    rw [cardg]; split_ifs at hcg <;> omega)
  obtain ⟨i1, v1⟩ := product_exactness hB₀ hI hfd hgd hfr hgr hf2' hg2'
  have e : (fun x : ℝ => (T (x : ℂ)).re) = fun x : ℝ =>
      α * (x * ((f (x : ℂ)).re * (g (x : ℂ)).re)) + β * ((f (x : ℂ)).re * (g (x : ℂ)).re) :=
    funext fun x => by rw [hre x]; ring
  rw [e]
  by_cases hα : α = 0
  · subst hα
    simp only [zero_mul, zero_add]
    refine ⟨i1.const_mul β, ?_⟩
    rw [integral_const_mul, integral_const_mul, v1]
  · have hf3' : InAiryClass (fun z => z * f z ^ 2) := hf3 (by
      rw [cardf]; simp only [hα, ite_false] at hcf; omega)
    have hg3' : InAiryClass (fun z => z * g z ^ 2) := hg3 (by
      rw [cardg]; simp only [hα, ite_false] at hcg; omega)
    obtain ⟨i2, v2⟩ := product_exactness_weighted hB₀ hI hfd hgd hfr hgr hf2' hg2' hf3' hg3'
    have j1 := integrable_product hfd hgd hfr hgr hf2' hg2'
    have j2 := integrable_product_weighted hfd hgd hfr hgr hf3' hg3'
    have lin : ∀ (m : Measure ℝ) (φ ψ : ℝ → ℝ), Integrable φ m → Integrable ψ m →
        ∫ x, (α * φ x + β * ψ x) ∂m = α * ∫ x, φ x ∂m + β * ∫ x, ψ x ∂m := fun m φ ψ hφ hψ => by
      rw [integral_add (hφ.const_mul α) (hψ.const_mul β), integral_const_mul, integral_const_mul]
    refine ⟨(i2.const_mul α).add (i1.const_mul β), ?_⟩
    rw [lin ν _ _ i2 i1, lin volume _ _ j2 j1, v1, v2]

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.wr_split_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wr_split_exact

end FormalResearch.ModularBootstrap.Rigidity
