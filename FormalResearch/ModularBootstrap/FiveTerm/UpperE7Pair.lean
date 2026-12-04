module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Chart
public import FormalResearch.ModularBootstrap.Upper.Bump.Value

/-!
# FIVE-U package E7, part 8: the real pair product is continuous and strictly positive

For widths `0 < ε_k ≤ 1/8` and `χ_k ≥ 0` with `∑ e^{-π χ_k} < ∞`, the pair product `r(x) = Re ∏'_k pairT(χ_k, ε_k)(x)` is
a continuous function of the real `x` (`continuous_pairR`) and is strictly positive (`pairR_pos`): every factor
`blaschkePairQ` is positive at real points and `‖pairT - 1‖` is summable (`blaschkeT_pair_sub_one_le`).
Concrete comb: `pairProdR P c x` (`pairProdR_pos`, `continuous_pairProdR`, `BD_real`), with `0 < ε'_k` from `0 < cosh_m1`
(`epsPrime_pos`).  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Design
open FormalResearch.ModularBootstrap.Upper.Positivity FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE6

/-- The real pair product. -/
noncomputable def pairR (χ ε : ℕ → ℝ) (x : ℝ) : ℝ := (∏' k, pairT (χ k) (ε k) (x : ℂ)).re

lemma summable_pair_sub_one (χ ε : ℕ → ℝ) (hχ : ∀ k, 0 ≤ χ k) (hε : ∀ k, |ε k| ≤ 1 / 8)
    (hsum : Summable fun k => Real.exp (-π * χ k)) (x : ℝ) :
    Summable fun k => ‖pairT (χ k) (ε k) (x : ℂ) - 1‖ := by
  set R := |x| with hR
  have hR0 : 0 ≤ R := abs_nonneg x
  have h_ev : ∀ᶠ k in cofinite, R + 2 ≤ χ k := by
    have ht := hsum.tendsto_cofinite_zero
    have hpos : 0 < Real.exp (-π * (R + 2)) := Real.exp_pos _
    filter_upwards [ht.eventually (gt_mem_nhds hpos)] with k hk
    by_contra hlt
    push Not at hlt
    have : Real.exp (-π * (R + 2)) ≤ Real.exp (-π * χ k) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    linarith
  refine Summable.of_norm_bounded_eventually (g := fun k => 32 * Real.exp (π * R) * Real.exp (-π * χ k))
    (hsum.mul_left _) ?_
  filter_upwards [h_ev] with k hk
  rw [norm_norm]
  exact blaschkeT_pair_sub_one_le (hε k) (hχ k) hR0 (by simp [hR]) hk

theorem pairR_pos (χ ε : ℕ → ℝ) (hχ : ∀ k, 0 ≤ χ k) (hε0 : ∀ k, 0 < ε k) (hε : ∀ k, ε k ≤ 1 / 8)
    (hsum : Summable fun k => Real.exp (-π * χ k)) (x : ℝ) : 0 < pairR χ ε x := by
  have hb : ∀ k, |ε k| ≤ 1 / 8 := fun k => by rw [abs_of_pos (hε0 k)]; exact hε k
  obtain ⟨r, hr0, hr, -⟩ := pairProd_real χ ε hχ hb hsum x
  have hne : ∏' k, pairT (χ k) (ε k) (x : ℂ) ≠ 0 := by
    have := tprod_one_add_ne_zero_of_summable (f := fun k => pairT (χ k) (ε k) (x : ℂ) - 1) (ι := ℕ)
      (fun k => ?_) (summable_pair_sub_one χ ε hχ hb hsum x)
    · simpa using this
    · have hq : 0 < blaschkePairQ (χ k) (ε k) x := Upper.Bump.blaschkePairQ_pos_of_eps (hε0 k) ((hε k).trans (by norm_num))
      have : pairT (χ k) (ε k) (x : ℂ) = ((blaschkePairQ (χ k) (ε k) x : ℝ) : ℂ) := pairT_ofReal _ _ _
      rw [add_sub_cancel, this]
      exact_mod_cast hq.ne'
  have hr' : pairR χ ε x = r := by unfold pairR; rw [hr]; simp
  rw [hr']
  refine lt_of_le_of_ne hr0 (fun h => hne ?_)
  rw [hr, ← h]; simp

theorem continuous_pairR (χ ε : ℕ → ℝ) (hχ : ∀ k, 0 ≤ χ k) (hε : ∀ k, |ε k| ≤ 1 / 8)
    (hsum : Summable fun k => Real.exp (-π * χ k)) : Continuous (pairR χ ε) := by
  have hd := comb_pairProd_differentiableOn χ ε hχ hε hsum
  have hopen : IsOpen {b : ℂ | |b.im| < 7 / 8} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hc : ContinuousOn (fun b : ℂ => ∏' k, pairT (χ k) (ε k) b) {b : ℂ | |b.im| < 7 / 8} := hd.continuousOn
  have h2 : Continuous (fun x : ℝ => ∏' k, pairT (χ k) (ε k) (x : ℂ)) := by
    refine continuousOn_univ.mp ?_
    refine hc.comp Complex.continuous_ofReal.continuousOn (fun x _ => ?_)
    simp
  exact Complex.continuous_re.comp h2

/-- The concrete real pair product of the comb. -/
noncomputable def pairProdR (P : UpperParams) (c : ℝ) : ℝ → ℝ :=
  pairR (fun j => chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) (fun j => epsPrime P c (j + 2))

theorem pairProdR_pos (P : UpperParams) {c : ℝ} (hc : 0 < c) (h0 : ∀ k, 2 ≤ k → 0 < epsPrime P c k)
    (h8 : ∀ k, 2 ≤ k → epsPrime P c k ≤ 1 / 8) (x : ℝ) : 0 < pairProdR P c x :=
  pairR_pos _ _ (fun _ => chiTilde_nn ..) (fun j => h0 _ (by omega)) (fun j => h8 _ (by omega))
    (by simpa only [neg_mul] using summable_exp_neg_pi_chiTilde P.toCutoffParams hc) x

theorem continuous_pairProdR (P : UpperParams) {c : ℝ} (hc : 0 < c) (h0 : ∀ k, 2 ≤ k → 0 ≤ epsPrime P c k)
    (h8 : ∀ k, 2 ≤ k → epsPrime P c k ≤ 1 / 8) : Continuous (pairProdR P c) :=
  continuous_pairR _ _ (fun _ => chiTilde_nn ..)
    (fun j => by rw [abs_of_nonneg (h0 _ (by omega))]; exact h8 _ (by omega))
    (by simpa only [neg_mul] using summable_exp_neg_pi_chiTilde P.toCutoffParams hc)

/-- The comb at a real point: `B_D(x) = t(x) · r(x)` with `r = pairProdR`. -/
theorem BD_real (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) (h0 : ∀ k, 2 ≤ k → 0 ≤ epsPrime P c k)
    (h8 : ∀ k, 2 ≤ k → epsPrime P c k ≤ 1 / 8) (x : ℝ) :
    BD P c d (x : ℂ) = ((firstFac P.toCutoffParams c d x * pairProdR P c x : ℝ) : ℂ) ∧
      uProf P c d x = (EeExt (delta P.toCutoffParams c) (x : ℂ)).re * (firstFac P.toCutoffParams c d x * pairProdR P c x) := by
  have hb : ∀ k, |epsPrime P c (k + 2)| ≤ 1 / 8 := fun k => by
    rw [abs_of_nonneg (h0 _ (by omega))]; exact h8 _ (by omega)
  obtain ⟨r, hr0, hr, -⟩ := pairProd_real
    (fun j => chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) (fun j => epsPrime P c (j + 2))
    (fun _ => chiTilde_nn ..) hb
    (by simpa only [neg_mul] using summable_exp_neg_pi_chiTilde P.toCutoffParams hc) x
  have hr' : pairProdR P c x = r := by unfold pairProdR pairR; rw [hr]; simp
  obtain ⟨r2, -, hBD, hu⟩ := uProf_eq_all P hc d h0 h8 x
  have hT : blaschkeT (chi1 P.toCutoffParams c d : ℂ) (x : ℂ) = ((firstFac P.toCutoffParams c d x : ℝ) : ℂ) :=
    blaschkeT_ofReal_eq _ _
  have hBD' : BD P c d (x : ℂ) = ((firstFac P.toCutoffParams c d x * pairProdR P c x : ℝ) : ℂ) := by
    unfold BD; rw [hT, hr', hr]; push_cast; ring
  refine ⟨hBD', ?_⟩
  unfold uProf h0Vir
  rw [hBD', Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- `0 < cosh_m1 ∧ 0 < Mc'` at the quantile give `0 < ε'_k`. -/
lemma epsPrime_pos (P : UpperParams) {c : ℝ} {k : ℕ} (hk : 0 < coshm1 P c k)
    (hM : 0 < deriv (Mc P.toCutoffParams c) (chiSh P.toCutoffParams c (k : ℝ))) : 0 < epsPrime P c k := by
  unfold epsPrime eta etaOfCoshm1
  refine div_pos (div_pos ?_ (by positivity)) hM
  rw [max_eq_left hk.le]
  exact Real.arcosh_pos (by linarith)

/-! ### Over `D : UpperDatum` (`FIVE-W` U9) -/

/-- The concrete real pair product of the comb over `D : UpperDatum`. -/
noncomputable def pairProdROf (D : UpperDatum) (P : UpperParams) (c : ℝ) : ℝ → ℝ :=
  pairR (fun j => UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((j + 2 : ℕ) : ℝ))
    (fun j => epsPrimeOf D P c (j + 2))

theorem pairProdROf_pos (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c)
    (h0 : ∀ k, 2 ≤ k → 0 < epsPrimeOf D P c k) (h8 : ∀ k, 2 ≤ k → epsPrimeOf D P c k ≤ 1 / 8)
    (x : ℝ) : 0 < pairProdROf D P c x :=
  pairR_pos _ _ (fun _ => UpperE6.chiTildeOf_nn ..) (fun j => h0 _ (by omega)) (fun j => h8 _ (by omega))
    (by simpa only [neg_mul] using UpperE6.summable_exp_neg_pi_chiTildeOf_e6 D.toOuterTipDatum P.toCutoffParams hc) x

theorem continuous_pairProdROf (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c)
    (h0 : ∀ k, 2 ≤ k → 0 ≤ epsPrimeOf D P c k) (h8 : ∀ k, 2 ≤ k → epsPrimeOf D P c k ≤ 1 / 8) :
    Continuous (pairProdROf D P c) :=
  continuous_pairR _ _ (fun _ => UpperE6.chiTildeOf_nn ..)
    (fun j => by rw [abs_of_nonneg (h0 _ (by omega))]; exact h8 _ (by omega))
    (by simpa only [neg_mul] using UpperE6.summable_exp_neg_pi_chiTildeOf_e6 D.toOuterTipDatum P.toCutoffParams hc)

/-- The comb at a real point over `D : UpperDatum`: `B_D^{(D)}(x) = t(x) · r(x)` with `r = pairProdROf`. -/
theorem BD_realOf (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ)
    (h0 : ∀ k, 2 ≤ k → 0 ≤ epsPrimeOf D P c k) (h8 : ∀ k, 2 ≤ k → epsPrimeOf D P c k ≤ 1 / 8)
    (x : ℝ) :
    BDOf D P c d (x : ℂ) = ((firstFacOf D.toOuterTipDatum P.toCutoffParams c d x * pairProdROf D P c x : ℝ) : ℂ) ∧
      uProfOf D P c d x = (D.EeExt (delta P.toCutoffParams c) (x : ℂ)).re *
        (firstFacOf D.toOuterTipDatum P.toCutoffParams c d x * pairProdROf D P c x) := by
  have hb : ∀ k, |epsPrimeOf D P c (k + 2)| ≤ 1 / 8 := fun k => by
    rw [abs_of_nonneg (h0 _ (by omega))]; exact h8 _ (by omega)
  obtain ⟨r, hr0, hr, -⟩ := pairProd_real
    (fun j => UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((j + 2 : ℕ) : ℝ))
    (fun j => epsPrimeOf D P c (j + 2))
    (fun _ => UpperE6.chiTildeOf_nn ..) hb
    (by simpa only [neg_mul] using UpperE6.summable_exp_neg_pi_chiTildeOf_e6 D.toOuterTipDatum P.toCutoffParams hc) x
  have hr' : pairProdROf D P c x = r := by unfold pairProdROf pairR; rw [hr]; simp
  obtain ⟨r2, -, hBD, hu⟩ := uProfOf_eq_all D P hc d h0 h8 x
  have hT : blaschkeT (UpperE1.chi1Of D.toOuterTipDatum P.toCutoffParams c d : ℂ) (x : ℂ) =
      ((firstFacOf D.toOuterTipDatum P.toCutoffParams c d x : ℝ) : ℂ) :=
    blaschkeT_ofReal_eq _ _
  have hBD' : BDOf D P c d (x : ℂ) =
      ((firstFacOf D.toOuterTipDatum P.toCutoffParams c d x * pairProdROf D P c x : ℝ) : ℂ) := by
    unfold BDOf; rw [hT, hr', hr]; push_cast; ring
  refine ⟨hBD', ?_⟩
  unfold uProfOf h0Of
  rw [hBD', Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- `0 < cosh_m1 ∧ 0 < Mc'` at the quantile give `0 < ε'_k`, over `D : UpperDatum`. -/
lemma epsPrimeOf_pos (D : UpperDatum) (P : UpperParams) {c : ℝ} {k : ℕ} (hk : 0 < coshm1Of D P c k)
    (hM : 0 < deriv (UpperE1.McOf D.toOuterStripDatum P.toCutoffParams c)
      (UpperE1.chiShOf D.toOuterStripDatum P.toCutoffParams c (k : ℝ))) : 0 < epsPrimeOf D P c k := by
  unfold epsPrimeOf etaOf etaOfCoshm1
  refine div_pos (div_pos ?_ (by positivity)) hM
  rw [max_eq_left hk.le]
  exact Real.arcosh_pos (by linarith)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pairProdROf_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairProdROf_pos

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.BD_realOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BD_realOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pairProdR_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairProdR_pos

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.continuous_pairProdR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuous_pairProdR

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
