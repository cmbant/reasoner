module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Split
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE5Strip

/-!
# FIVE-U package E7, part 93: `log pairTail` as a sum of the logarithms of the pair moduli (`TauTailReg`)

`logPairTail_hasSum`: for `ε'_k ≤ 1/8` (`k ≥ 2`) and `0 < ε'_k` (`k ≥ K + 2`), `HasSum (j ↦ log Q_{j+K+2}(x)) (log pairTail_K(x))`, `Q_k = pairQ`.
The real pair product is the limit of the finite products of the positive moduli (`pairProd_real`), and `log` is continuous at
`pairTail_K(x) > 0` (`pairProdR_split`).  Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.FiveTerm.UpperE6 FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem logPairTail_hasSum (P : UpperParams) {c : ℝ} (hc : 0 < c) (K : ℕ) (h0 : ∀ k, K + 2 ≤ k → 0 < epsPrime P c k)
    (h8 : ∀ k, 2 ≤ k → epsPrime P c k ≤ 1 / 8) (x : ℝ) :
    HasSum (fun j : ℕ => Real.log (pairQ P c (j + K + 2) x)) (Real.log (pairTail P c K x)) := by
  have hχ : ∀ j : ℕ, 0 ≤ chiTilde P.toCutoffParams c (((j + K) + 2 : ℕ) : ℝ) := fun _ => chiTilde_nn ..
  have hsum : Summable fun j : ℕ => Real.exp (-π * chiTilde P.toCutoffParams c (((j + 2 : ℕ)) : ℝ)) := by
    simpa only [neg_mul] using summable_exp_neg_pi_chiTilde P.toCutoffParams hc
  have hsumK : Summable fun j : ℕ => Real.exp (-π * chiTilde P.toCutoffParams c (((j + K) + 2 : ℕ) : ℝ)) := by
    have := (summable_nat_add_iff K).2 hsum
    refine this.congr (fun j => ?_)
    congr 3
  have hb : ∀ j : ℕ, |epsPrime P c ((j + K) + 2)| ≤ 1 / 8 := fun j => by
    rw [abs_of_pos (h0 _ (by omega))]; exact h8 _ (by omega)
  obtain ⟨r, hr0, hr, htend⟩ := pairProd_real (fun j : ℕ => chiTilde P.toCutoffParams c (((j + K) + 2 : ℕ) : ℝ))
    (fun j => epsPrime P c ((j + K) + 2)) hχ hb hsumK x
  have hpt : pairTail P c K x = r := by unfold pairTail pairR; rw [hr]; simp
  have hrpos : 0 < pairTail P c K x :=
    pairR_pos _ _ hχ (fun j => h0 _ (by omega)) (fun j => h8 _ (by omega)) hsumK x
  have hQ : ∀ j : ℕ, 0 < blaschkePairQ (chiTilde P.toCutoffParams c (((j + K) + 2 : ℕ) : ℝ))
      (epsPrime P c ((j + K) + 2)) x := fun j =>
    pairQ_pos P (by omega : 2 ≤ (j + K) + 2) (h0 _ (by omega)) (h8 _ (by omega)) x
  rw [hpt] at hrpos ⊢
  have hlog := (Real.continuousAt_log hrpos.ne').tendsto.comp htend
  unfold HasSum
  refine hlog.congr (fun s => ?_)
  simp only [Function.comp]
  rw [Real.log_prod fun j _ => (hQ j).ne']
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold pairQ
  congr 3

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.logPairTail_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms logPairTail_hasSum

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem logPairTail_hasSumOf (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) (K : ℕ) (h0 : ∀ k, K + 2 ≤ k → 0 < epsPrimeOf D P c k)
    (h8 : ∀ k, 2 ≤ k → epsPrimeOf D P c k ≤ 1 / 8) (x : ℝ) :
    HasSum (fun j : ℕ => Real.log (pairQOf D P c (j + K + 2) x)) (Real.log (pairTailOf D P c K x)) := by
  have hχ : ∀ j : ℕ, 0 ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((j + K) + 2 : ℕ) : ℝ) := fun _ => chiTildeOf_nn D.toOuterTipDatum ..
  have hsum : Summable fun j : ℕ => Real.exp (-π * chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((j + 2 : ℕ)) : ℝ)) := by
    simpa only [neg_mul] using UpperE5.summable_exp_neg_pi_chiTildeOf D.toOuterTipDatum P.toCutoffParams hc
  have hsumK : Summable fun j : ℕ => Real.exp (-π * chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((j + K) + 2 : ℕ) : ℝ)) := by
    have := (summable_nat_add_iff K).2 hsum
    refine this.congr (fun j => ?_)
    congr 3
  have hb : ∀ j : ℕ, |epsPrimeOf D P c ((j + K) + 2)| ≤ 1 / 8 := fun j => by
    rw [abs_of_pos (h0 _ (by omega))]; exact h8 _ (by omega)
  obtain ⟨r, hr0, hr, htend⟩ := pairProd_real (fun j : ℕ => chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((j + K) + 2 : ℕ) : ℝ))
    (fun j => epsPrimeOf D P c ((j + K) + 2)) hχ hb hsumK x
  have hpt : pairTailOf D P c K x = r := by unfold pairTailOf pairR; rw [hr]; simp
  have hrpos : 0 < pairTailOf D P c K x :=
    pairR_pos _ _ hχ (fun j => h0 _ (by omega)) (fun j => h8 _ (by omega)) hsumK x
  have hQ : ∀ j : ℕ, 0 < blaschkePairQ (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((j + K) + 2 : ℕ) : ℝ))
      (epsPrimeOf D P c ((j + K) + 2)) x := fun j =>
    pairQOf_pos D P (by omega : 2 ≤ (j + K) + 2) (h0 _ (by omega)) (h8 _ (by omega)) x
  rw [hpt] at hrpos ⊢
  have hlog := (Real.continuousAt_log hrpos.ne').tendsto.comp htend
  unfold HasSum
  refine hlog.congr (fun s => ?_)
  simp only [Function.comp]
  rw [Real.log_prod fun j _ => (hQ j).ne']
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold pairQOf
  congr 3


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.logPairTail_hasSumOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms logPairTail_hasSumOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
