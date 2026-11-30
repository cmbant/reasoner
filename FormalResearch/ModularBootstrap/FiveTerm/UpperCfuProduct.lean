module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates
public import FormalResearch.ModularBootstrap.FiveTerm.OuterX
public import FormalResearch.ModularBootstrap.Upper.Design.DesignCombProps

/-!
# Normal convergence of the concrete upper comb

C11 (1)–(2), `cts:upper-design`, and K1(a). The tail of the concrete
`airySite` taper consists of shifted quantiles. A bounded shift in the
counting function lets us use the summable reference-quantile majorant.
The strip conclusions use the physical-width bound from C11 (1).
-/

@[expose] public section

open Complex Filter Set Topology
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Design

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

open OuterStrip

private lemma dphi_div_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ x : ℝ, xiStar ≤ x → |OuterStrip.dphi δ x / (2 * π)| ≤ M := by
  obtain ⟨C, hC, _, _, _, _, L, hL⟩ := outerS2
  refine ⟨(C + |L| + π / 2) / (2 * π), by positivity, fun δ x hx => ?_⟩
  rcases hx.eq_or_lt with rfl | hx
  · rw [dphi_xiStar, zero_div, abs_zero]
    positivity
  have hExp : Real.exp (-(π * x)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg Real.pi_pos.le (xiStar_pos.le.trans hx.le)))
  have hθ : |thetaOutX x| ≤ C + |L| :=
    calc
      |thetaOutX x| = |thetaOutX x - L + L| := by rw [sub_add_cancel]
      _ ≤ |thetaOutX x - L| + |L| := abs_add_le _ _
      _ ≤ C + |L| := add_le_add
        ((hL x hx).trans (mul_le_of_le_one_right hC.le hExp)) le_rfl
  have harg (t : ℝ) : |Real.arctan t| ≤ π / 2 :=
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan t).le, (Real.arctan_lt_pi_div_two t).le⟩
  rw [abs_div, abs_of_pos (show 0 < 2 * π by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    |OuterStrip.dphi δ x| ≤ |thetaOutX x| +
        (1 / 2 : ℝ) * (|Real.arctan ((1 - δ) * yOfX x)| + |Real.arctan (yOfX x)|) := by
      unfold OuterStrip.dphi
      exact (abs_add_le _ _).trans (by
        rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        gcongr
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (Real.arctan ((1 - δ) * yOfX x)) (-Real.arctan (yOfX x)))
    _ ≤ C + |L| + π / 2 := by
      linarith only [hθ, harg ((1 - δ) * yOfX x), harg (yOfX x)]

private lemma chiSh_set_nonempty {P : CutoffParams} {c a M : ℝ} (hc : 0 < c)
    (hM : 0 ≤ M) (ha : 1 / 4 ≤ a)
    (hbound : ∀ x : ℝ, xiStar ≤ x → |OuterStrip.dphi (delta P c) x / (2 * π)| ≤ M) :
    {x : ℝ | xiStar ≤ x ∧ a - 1 / 4 ≤ Mc P c x}.Nonempty := by
  have hindex : 1 / 4 ≤ a + M := by linarith only [ha, hM]
  obtain ⟨hx, hN⟩ := chiQuantile_spec hc hindex
  refine ⟨chiQuantile c (a + M), hx, ?_⟩
  unfold Mc
  linarith only [hN, (abs_le.mp (hbound _ hx)).1]

private lemma chiQuantile_le_chiSh {P : CutoffParams} {c a j M : ℝ} (hc : 0 < c)
    (hM : 0 ≤ M) (hj : 1 / 4 ≤ j) (ha : j + M ≤ a)
    (hbound : ∀ x : ℝ, xiStar ≤ x → |OuterStrip.dphi (delta P c) x / (2 * π)| ≤ M) :
    chiQuantile c j ≤ chiSh P c a := by
  unfold chiSh
  apply le_csInf (chiSh_set_nonempty hc hM (by linarith only [hj, ha, hM]) hbound)
  rintro x ⟨hx, hcross⟩
  obtain ⟨hq, hN⟩ := chiQuantile_spec hc hj
  apply le_of_not_gt
  intro hlt
  have hstrict : c * cumulN x < c * cumulN (chiQuantile c j) :=
    mul_lt_mul_of_pos_left (cumulN_strictMonoOn hx hq hlt) hc
  unfold Mc at hcross
  linarith only [hcross, ha, hN, hstrict, (abs_le.mp (hbound x hx)).2]

private lemma chiTilde_nonneg (P : CutoffParams) (c a : ℝ) : 0 ≤ chiTilde P c a := by
  have hInf (f : ℝ → Prop) : 0 ≤ sInf {x : ℝ | xiStar ≤ x ∧ f x} := by
    apply Real.sInf_nonneg
    exact fun _ hx => xiStar_pos.le.trans hx.1
  unfold chiTilde
  split
  · exact hInf _
  · exact hInf _

/-- C11 (1), `cts:upper-design`: exponential summability of the concrete tapered
sites, using only positive charge. The shifted counting function has bounded
phase correction and the Airy taper alters only finitely many terms. -/
theorem summable_exp_neg_pi_chiTilde (P : CutoffParams) {c : ℝ} (hc : 0 < c) :
    Summable (fun j : ℕ => Real.exp (-(π * chiTilde P c ((j + 2 : ℕ) : ℝ)))) := by
  obtain ⟨M, hM, hbound⟩ := dphi_div_bound
  obtain ⟨N, hN⟩ := exists_nat_gt (max M (2 * (Nsplit P c : ℝ)))
  apply (summable_nat_add_iff N).mp
  refine (summable_exp_neg_pi_chiQuantile hc 1).of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    (fun j => ?_)
  have h₁ : M ≤ (N : ℝ) := (le_max_left _ _).trans hN.le
  have h₂ : 2 * (Nsplit P c : ℝ) < ((j + N + 2 : ℕ) : ℝ) := by
    push_cast
    linarith only [(le_max_right M (2 * (Nsplit P c : ℝ))).trans_lt hN,
      Nat.cast_nonneg (α := ℝ) j]
  simp only [chiTilde, ite_eq_right (not_le.mpr h₂)]
  simp only [← neg_mul]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr Real.pi_pos.le)
  have hindex : ((1 + 1 + j : ℕ) : ℝ) = ((j + 2 : ℕ) : ℝ) := by congr 1; omega
  rw [hindex]
  refine chiQuantile_le_chiSh hc hM ?_ ?_ (hbound (delta P c))
  · push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) j]
  · push_cast
    linarith only [h₁]

/-- K1(a) for the C11 comb. The concrete pair product converges locally uniformly
on the full open strip `|Im b| < 7/8` under the C11 physical-width bound. -/
theorem bd_pair_hasProdLocallyUniformlyOn {P : UpperParams} {c : ℝ} (hc : 0 < c)
    (hw : ∀ k : ℕ, 2 ≤ k → |epsPrime P c k| ≤ 1 / 8) :
    HasProdLocallyUniformlyOn (fun j b => pairT (chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) (epsPrime P c (j + 2)) b)
      (fun b => ∏' j, pairT (chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) (epsPrime P c (j + 2)) b) {b : ℂ | |b.im| < 7 / 8} :=
  comb_pairProd_hasProdLocallyUniformlyOn
    (fun j => chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) (fun j => epsPrime P c (j + 2))
    (fun _ => chiTilde_nonneg ..)
    (fun j => hw (j + 2) (by omega)) (by simpa only [neg_mul] using summable_exp_neg_pi_chiTilde P.toCutoffParams hc)

/-- K1(a) and C11 (2): the concrete `BD` is holomorphic across the closed
Hankel substrip and has modulus at most one there. The physical-width bound
is the only C11 site estimate assumed. -/
theorem bd_strip {P : UpperParams} {c d : ℝ} (hc : 0 < c)
    (hw : ∀ k : ℕ, 2 ≤ k → |epsPrime P c k| ≤ 1 / 8) :
    DifferentiableOn ℂ (BD P c d) {b : ℂ | |b.im| < 7 / 8} ∧
      ∀ b : ℂ, |b.im| ≤ 1 / 2 → ‖BD P c d b‖ ≤ 1 := by
  let χ (j : ℕ) := chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ)
  let ε (j : ℕ) := epsPrime P c (j + 2)
  have hχ : ∀ j, 0 ≤ χ j := fun _ => chiTilde_nonneg ..
  have hε : ∀ j, |ε j| ≤ 1 / 8 := fun j => hw (j + 2) (by omega)
  have hs : Summable (fun j => Real.exp (-π * χ j)) := by
    simpa only [χ, neg_mul] using summable_exp_neg_pi_chiTilde P.toCutoffParams hc
  constructor
  · unfold BD
    refine DifferentiableOn.mul (fun b hb => ?_) (comb_pairProd_differentiableOn χ ε hχ hε hs)
    refine (differentiableAt_blaschkeT ?_).differentiableWithinAt
    simpa only [ofReal_im, abs_zero, add_zero] using
      (show |b.im| < 7 / 8 from hb).trans (by norm_num : (7 : ℝ) / 8 < 1)
  · intro b hb
    unfold BD
    rw [norm_mul]
    exact (mul_le_mul (norm_blaschkeT_real_le_one _ hb)
      (comb_pairProd_norm_le_one χ ε hχ hε hs hb) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

lemma bd_neg (P : UpperParams) (c d : ℝ) (b : ℂ) : BD P c d (-b) = BD P c d b := by
  simp only [BD, blaschkeT_neg_b, pairT_neg]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.summable_exp_neg_pi_chiTilde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms summable_exp_neg_pi_chiTilde

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.bd_pair_hasProdLocallyUniformlyOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bd_pair_hasProdLocallyUniformlyOn

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.bd_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bd_strip

end FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
