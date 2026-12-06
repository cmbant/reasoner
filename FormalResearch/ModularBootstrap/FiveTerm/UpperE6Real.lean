module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuProduct
public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatum
public import FormalResearch.ModularBootstrap.Upper.Positivity.DesignReal

/-!
# FIVE-U package E6, step S0-S1: the comb on the real axis and monotonicity in the widths
(Lemma C12 (1), `cts:regII-fl`, TeX lines 1017-1027)

For real `x` the pair factors `T_{χ+iε}(x) T_{χ-iε}(x)` of the comb `B_D` are the nonnegative reals
`blaschkePairQ χ ε x`, so `B_D(x)` is a nonnegative real number once `x ≥ χ'_1`.  Because
`blaschkePairQ χ ε x` is nondecreasing in `ε ∈ [0, 1/2]` (`blaschkePairQ_mono_eps`), replacing the widths of a
comb by smaller ones can only decrease its value on the real axis (the comparison `B_D ≥ B_D^{II}` of the proof of
C12 (1)).  Class: proved.

* `pairProd_real`: for `0 ≤ ε_k ≤ 1/8` the infinite pair product at a real point is a real number `r ≥ 0`, the limit of the
  finite products of `blaschkePairQ`.
* `pairProd_real_mono`: `ε_k ≤ ε'_k` implies `r ≤ r'`.
* `BDw`: the concrete comb with the widths replaced by an arbitrary sequence; `BDw P c d (epsPrime P c) = BD P c d`.
* `bdw_real_mono`: monotonicity of the real value of `BDw` in the widths, on `x > χ'_1`; `bd_ge_comparison` is the
  comparison `B_D^{II} ≤ B_D`; `uProf_eq`: `u = Re ℰ_δ · B_D(x)` with `B_D(x) ≥ 0` real.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Design
open FormalResearch.ModularBootstrap.Upper.Positivity FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-- The pair product at a real point is the limit of the finite products of `blaschkePairQ`: a real number `r ≥ 0`. -/
theorem pairProd_real (χ ε : ℕ → ℝ) (hχ : ∀ k, 0 ≤ χ k) (hε : ∀ k, |ε k| ≤ 1 / 8)
    (hsum : Summable fun k => Real.exp (-π * χ k)) (x : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∏' k, pairT (χ k) (ε k) (x : ℂ) = (r : ℂ) ∧
      Tendsto (fun s : Finset ℕ => ∏ k ∈ s, blaschkePairQ (χ k) (ε k) x) atTop (𝓝 r) := by
  have hhas : HasProd (fun k => pairT (χ k) (ε k) (x : ℂ)) (∏' k, pairT (χ k) (ε k) (x : ℂ)) :=
    (comb_pairProd_hasProdLocallyUniformlyOn χ ε hχ hε hsum).hasProd
      (by simp : (x : ℂ) ∈ {b : ℂ | |b.im| < 7 / 8})
  have hq0 : ∀ k, 0 ≤ blaschkePairQ (χ k) (ε k) x := fun k => by
    unfold blaschkePairQ; positivity
  have hpart : ∀ s : Finset ℕ, ∏ k ∈ s, pairT (χ k) (ε k) (x : ℂ) =
      ((∏ k ∈ s, blaschkePairQ (χ k) (ε k) x : ℝ) : ℂ) := fun s => by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun k _ => pairT_ofReal _ _ _
  have hre : Tendsto (fun s : Finset ℕ => ∏ k ∈ s, blaschkePairQ (χ k) (ε k) x) atTop
      (𝓝 (∏' k, pairT (χ k) (ε k) (x : ℂ)).re) := by
    have h1 := Complex.continuous_re.continuousAt.tendsto.comp hhas
    refine h1.congr (fun s => ?_)
    simp only [Function.comp, hpart s, Complex.ofReal_re]
  have him : (∏' k, pairT (χ k) (ε k) (x : ℂ)).im = 0 := by
    have h1 := Complex.continuous_im.continuousAt.tendsto.comp hhas
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr (fun s => ?_))
    simp only [Function.comp, hpart s, Complex.ofReal_im]
  refine ⟨(∏' k, pairT (χ k) (ε k) (x : ℂ)).re, ?_, ?_, hre⟩
  · exact ge_of_tendsto hre (Eventually.of_forall fun s => Finset.prod_nonneg fun k _ => hq0 k)
  · exact Complex.ext (by simp) (by simp [him])

/-- **Monotonicity of the real pair product in the widths** (`blaschkePairQ_mono_eps` termwise). -/
theorem pairProd_real_mono (χ ε ε' : ℕ → ℝ) (hχ : ∀ k, 0 ≤ χ k) (hε0 : ∀ k, 0 ≤ ε k)
    (hεε' : ∀ k, ε k ≤ ε' k) (hε' : ∀ k, ε' k ≤ 1 / 8)
    (hsum : Summable fun k => Real.exp (-π * χ k)) (x : ℝ) :
    ∃ r r' : ℝ, 0 ≤ r ∧ r ≤ r' ∧ ∏' k, pairT (χ k) (ε k) (x : ℂ) = (r : ℂ) ∧
      ∏' k, pairT (χ k) (ε' k) (x : ℂ) = (r' : ℂ) := by
  have hb : ∀ k, |ε k| ≤ 1 / 8 := fun k => by
    rw [abs_of_nonneg (hε0 k)]; exact (hεε' k).trans (hε' k)
  have hb' : ∀ k, |ε' k| ≤ 1 / 8 := fun k => by
    rw [abs_of_nonneg ((hε0 k).trans (hεε' k))]; exact hε' k
  obtain ⟨r, hr0, hr, hrt⟩ := pairProd_real χ ε hχ hb hsum x
  obtain ⟨r', hr0', hr', hrt'⟩ := pairProd_real χ ε' hχ hb' hsum x
  refine ⟨r, r', hr0, ?_, hr, hr'⟩
  refine le_of_tendsto_of_tendsto hrt hrt' (Eventually.of_forall fun s => ?_)
  show ∏ k ∈ s, blaschkePairQ (χ k) (ε k) x ≤ ∏ k ∈ s, blaschkePairQ (χ k) (ε' k) x
  apply Finset.prod_le_prod₀
  · intro k _; unfold blaschkePairQ; exact norm_nonneg _
  · intro k _
    exact blaschkePairQ_mono_eps (χ k) x (hε0 k) (hεε' k) ((hε' k).trans (by norm_num))

/-- The concrete comb over `D : OuterTipDatum` with pair widths replaced by an arbitrary sequence `e`. -/
noncomputable def BDwOf (D : OuterTipDatum) (P : UpperParams) (c d : ℝ) (e : ℕ → ℝ) (b : ℂ) : ℂ :=
  blaschkeT (UpperE1.chi1Of D P.toCutoffParams c d : ℂ) b *
    ∏' j : ℕ, pairT (UpperE1.chiTildeOf D P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) (e (j + 2)) b

lemma BDwOf_epsPrimeOf (D : UpperDatum) (P : UpperParams) (c d : ℝ) :
    BDwOf D.toOuterTipDatum P c d (epsPrimeOf D P c) = BDOf D P c d := rfl

lemma sInf_nn (f : ℝ → Prop) : 0 ≤ sInf {x : ℝ | xiStar ≤ x ∧ f x} :=
  Real.sInf_nonneg fun _ hx => xiStar_pos.le.trans hx.1

lemma chiTildeOf_nn (D : OuterTipDatum) (P : CutoffParams) (c a : ℝ) :
    0 ≤ UpperE1.chiTildeOf D P c a := by
  unfold UpperE1.chiTildeOf UpperE1.tauHatInvOf
  split <;> exact sInf_nn _

lemma chi1Of_nn (D : OuterTipDatum) (P : CutoffParams) (c d : ℝ) :
    0 ≤ UpperE1.chi1Of D P c d := by
  unfold UpperE1.chi1Of UpperE1.tauHatInvOf
  exact sInf_nn _

private lemma dphiOf_div_bound_e6 (D : OuterStripDatum) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ x : ℝ, xiStar ≤ x → |D.dphi δ x / (2 * π)| ≤ M := by
  obtain ⟨C, hC, _, _, _, _, L, hL⟩ := outerS2Of D
  refine ⟨(C + |L| + π / 2) / (2 * π), by positivity, fun δ x hx => ?_⟩
  rcases hx.eq_or_lt with rfl | hx
  · have hd0 : D.dphi δ xiStar = 0 := by
      unfold OuterStripDatum.dphi OuterStripDatum.thetaOutX
      rw [tauOfX_xiStar, D.thetaOutT_zero, yOfX_xiStar]; simp
    rw [hd0, zero_div, abs_zero]; positivity
  have hExp : Real.exp (-(D.decayRateX * x)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg D.hDecayRateX_pos.le (xiStar_pos.le.trans hx.le)))
  have hθ : |D.thetaOutX x| ≤ C + |L| :=
    calc |D.thetaOutX x| = |D.thetaOutX x - L + L| := by rw [sub_add_cancel]
      _ ≤ |D.thetaOutX x - L| + |L| := abs_add_le _ _
      _ ≤ C + |L| := add_le_add ((hL x hx).trans (mul_le_of_le_one_right hC.le hExp)) le_rfl
  have harg (t : ℝ) : |Real.arctan t| ≤ π / 2 :=
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan t).le, (Real.arctan_lt_pi_div_two t).le⟩
  rw [abs_div, abs_of_pos (show 0 < 2 * π by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc |D.dphi δ x|
      ≤ |D.thetaOutX x| +
          (1 / 2 : ℝ) * (|Real.arctan ((1 - δ) * yOfX x)| + |Real.arctan (yOfX x)|) := by
        unfold OuterStripDatum.dphi
        exact (abs_add_le _ _).trans (by
          rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          gcongr
          simpa only [sub_eq_add_neg, abs_neg] using
            abs_add_le (Real.arctan ((1 - δ) * yOfX x)) (-Real.arctan (yOfX x)))
    _ ≤ C + |L| + π / 2 := by
        linarith only [hθ, harg ((1 - δ) * yOfX x), harg (yOfX x)]

private lemma chiShOf_set_nonempty_e6 (D : OuterStripDatum) {P : CutoffParams} {c a M : ℝ} (hc : 0 < c)
    (_hM : 0 ≤ M) (hbound : ∀ x : ℝ, xiStar ≤ x → |D.dphi (delta P c) x / (2 * π)| ≤ M) :
    {x : ℝ | xiStar ≤ x ∧ a - 1 / 4 ≤ UpperE1.McOf D P c x}.Nonempty := by
  have hindex : 1 / 4 ≤ max (1 / 4) (a + M) := le_max_left _ _
  obtain ⟨hx, hN⟩ := chiQuantile_spec hc hindex
  refine ⟨chiQuantile c (max (1 / 4) (a + M)), hx, ?_⟩
  unfold UpperE1.McOf
  have haM : a + M ≤ max (1 / 4) (a + M) := le_max_right _ _
  linarith only [hN, haM, (abs_le.mp (hbound _ hx)).1]

/-- For every `D : OuterStripDatum`, `c > 0`, and `a : ℝ`, `ξ_* ≤ chiShOf D P c a`. -/
lemma chiShOf_ge_xiStar (D : OuterStripDatum) (P : CutoffParams) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    xiStar ≤ UpperE1.chiShOf D P c a := by
  obtain ⟨M, hM, hbound⟩ := dphiOf_div_bound_e6 D
  unfold UpperE1.chiShOf
  exact le_csInf (chiShOf_set_nonempty_e6 D hc hM (hbound (delta P c))) fun _ hx => hx.1

/-- For every `c > 0` and `a : ℝ`, `chiTildeOf virasoroOuterTipDatum P c a = chiTilde P c a`. -/
lemma chiTildeOf_virasoro_pos (P : CutoffParams) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    UpperE1.chiTildeOf virasoroOuterTipDatum P c a = chiTilde P c a :=
  UpperE1.chiTildeOf_virasoro P c a (chiShOf_ge_xiStar virasoroOuterStripDatum P hc a)

/-- Function-level Virasoro bridge: for `c > 0`, `chiTildeOf virasoroOuterTipDatum P c = chiTilde P c`. -/
lemma chiTildeOf_virasoro_fun (P : CutoffParams) {c : ℝ} (hc : 0 < c) :
    UpperE1.chiTildeOf virasoroOuterTipDatum P c = chiTilde P c :=
  funext (chiTildeOf_virasoro_pos P hc)

/-- For `c > 0`, `xsplitOf virasoroOuterTipDatum P c = xsplit P c`. -/
lemma xsplitOf_virasoro_pos (P : CutoffParams) {c : ℝ} (hc : 0 < c) :
    UpperE1.xsplitOf virasoroOuterTipDatum P c = xsplit P c :=
  chiTildeOf_virasoro_pos P hc _

/-- For `c > 0`, `BDwOf virasoroOuterTipDatum P c d e = BDw P c d e` pointwise. -/
lemma BDwOf_virasoro (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) (e : ℕ → ℝ) (b : ℂ) :
    BDwOf virasoroOuterTipDatum P c d e b =
      blaschkeT (chi1 P.toCutoffParams c d : ℂ) b *
        ∏' j : ℕ, pairT (chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) (e (j + 2)) b := by
  unfold BDwOf
  rw [UpperE1.chi1Of_virasoro]
  congr 1
  exact tprod_congr fun j => by rw [chiTildeOf_virasoro_pos P.toCutoffParams hc]

private lemma chiQuantile_le_chiShOf_e6 (D : OuterStripDatum) {P : CutoffParams} {c a j M : ℝ} (hc : 0 < c)
    (hM : 0 ≤ M) (hj : 1 / 4 ≤ j) (ha : j + M ≤ a)
    (hbound : ∀ x : ℝ, xiStar ≤ x → |D.dphi (delta P c) x / (2 * π)| ≤ M) :
    chiQuantile c j ≤ UpperE1.chiShOf D P c a := by
  unfold UpperE1.chiShOf
  apply le_csInf (chiShOf_set_nonempty_e6 D hc hM hbound)
  rintro x ⟨hx, hcross⟩
  obtain ⟨hq, hN⟩ := chiQuantile_spec hc hj
  apply le_of_not_gt
  intro hlt
  have hstrict : c * cumulN x < c * cumulN (chiQuantile c j) :=
    mul_lt_mul_of_pos_left (cumulN_strictMonoOn hx hq hlt) hc
  unfold UpperE1.McOf at hcross
  linarith only [hcross, ha, hN, hstrict, (abs_le.mp (hbound x hx)).2]

/-- Exponential summability of the tapered sites `chiTildeOf D` for any `D : OuterTipDatum` and `c > 0`. -/
theorem summable_exp_neg_pi_chiTildeOf_e6 (D : OuterTipDatum) (P : CutoffParams) {c : ℝ} (hc : 0 < c) :
    Summable (fun j : ℕ => Real.exp (-(π * UpperE1.chiTildeOf D P c ((j + 2 : ℕ) : ℝ)))) := by
  obtain ⟨M, hM, hbound⟩ := dphiOf_div_bound_e6 D.toOuterStripDatum
  obtain ⟨N, hN⟩ := exists_nat_gt (max M (2 * (Nsplit P c : ℝ)))
  apply (summable_nat_add_iff N).mp
  refine (summable_exp_neg_pi_chiQuantile hc 1).of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun j => ?_
  have h₁ : M ≤ (N : ℝ) := (le_max_left _ _).trans hN.le
  have h₂ : 2 * (Nsplit P c : ℝ) < ((j + N + 2 : ℕ) : ℝ) := by
    push_cast
    linarith only [(le_max_right M (2 * (Nsplit P c : ℝ))).trans_lt hN, Nat.cast_nonneg (α := ℝ) j]
  simp only [UpperE1.chiTildeOf, ite_eq_right (not_le.mpr h₂)]
  simp only [← neg_mul]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr Real.pi_pos.le)
  have hindex : ((1 + 1 + j : ℕ) : ℝ) = ((j + 2 : ℕ) : ℝ) := by congr 1; omega
  rw [hindex]
  refine chiQuantile_le_chiShOf_e6 D.toOuterStripDatum hc hM ?_ ?_ (hbound (delta P c))
  · push_cast; linarith only [Nat.cast_nonneg (α := ℝ) j]
  · push_cast; linarith only [h₁]

/-- On `x > χ'_1^{(D)}` the value of `BDwOf D` is a real number `T_{χ'_1}(x) · r ≥ 0`, and it is monotone in
the widths (`e ≤ e'` in `[0, 1/8]` gives `BDwOf D e (x) ≤ BDwOf D e' (x)`). -/
theorem bdwOf_real_mono (D : OuterTipDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) (e e' : ℕ → ℝ)
    (h0 : ∀ k, 2 ≤ k → 0 ≤ e k) (hee : ∀ k, 2 ≤ k → e k ≤ e' k) (h8 : ∀ k, 2 ≤ k → e' k ≤ 1 / 8) {x : ℝ}
    (hx : UpperE1.chi1Of D P.toCutoffParams c d < x) :
    ∃ r r' : ℝ, 0 ≤ r ∧ r ≤ r' ∧ BDwOf D P c d e (x : ℂ) = (r : ℂ) ∧ BDwOf D P c d e' (x : ℂ) = (r' : ℂ) := by
  obtain ⟨p, p', hp0, hpp, hp, hp'⟩ := pairProd_real_mono
    (fun j => UpperE1.chiTildeOf D P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) (fun j => e (j + 2)) (fun j => e' (j + 2))
    (fun _ => chiTildeOf_nn D ..) (fun j => h0 _ (by omega)) (fun j => hee _ (by omega)) (fun j => h8 _ (by omega))
    (by simpa only [neg_mul] using summable_exp_neg_pi_chiTildeOf_e6 D P.toCutoffParams hc) x
  set t : ℝ := Real.tanh (π * (x - UpperE1.chi1Of D P.toCutoffParams c d) / 2) *
    Real.tanh (π * (x + UpperE1.chi1Of D P.toCutoffParams c d) / 2) with ht
  have hT : blaschkeT (UpperE1.chi1Of D P.toCutoffParams c d : ℂ) (x : ℂ) = (t : ℂ) := blaschkeT_ofReal_eq _ _
  have ht0 : 0 < t := tanh_prod_pos_of_lt (chi1Of_nn D ..) hx
  refine ⟨t * p, t * p', mul_nonneg ht0.le hp0, mul_le_mul_of_nonneg_left hpp ht0.le, ?_, ?_⟩
  · unfold BDwOf; rw [hT, hp]; push_cast; ring
  · unfold BDwOf; rw [hT, hp']; push_cast; ring

/-- Comparison of `BDOf D` with a comb of smaller widths (`0 ≤ e_k ≤ ε'_k^{(D)} ≤ 1/8`). -/
theorem bdOf_ge_comparison (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) (e : ℕ → ℝ)
    (h0 : ∀ k, 2 ≤ k → 0 ≤ e k) (hle : ∀ k, 2 ≤ k → e k ≤ epsPrimeOf D P c k)
    (h8 : ∀ k, 2 ≤ k → epsPrimeOf D P c k ≤ 1 / 8) {x : ℝ}
    (hx : UpperE1.chi1Of D.toOuterTipDatum P.toCutoffParams c d < x) :
    ∃ r r' : ℝ, 0 ≤ r ∧ r ≤ r' ∧ BDwOf D.toOuterTipDatum P c d e (x : ℂ) = (r : ℂ) ∧
      BDOf D P c d (x : ℂ) = (r' : ℂ) :=
  bdwOf_real_mono D.toOuterTipDatum P hc d e (epsPrimeOf D P c) h0 hle h8 hx

/-- The profile `uProfOf D` on the real axis: for `x > χ'_1^{(D)}`, `BDOf D (x) = r' ≥ 0` is real and
`uProfOf D P c d x = Re(D.EeExt δ x) · r'`. -/
theorem uProfOf_eq (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ)
    (h0 : ∀ k, 2 ≤ k → 0 ≤ epsPrimeOf D P c k) (h8 : ∀ k, 2 ≤ k → epsPrimeOf D P c k ≤ 1 / 8)
    {x : ℝ} (hx : UpperE1.chi1Of D.toOuterTipDatum P.toCutoffParams c d < x) :
    ∃ r : ℝ, 0 ≤ r ∧ BDOf D P c d (x : ℂ) = (r : ℂ) ∧
      uProfOf D P c d x = (D.EeExt (delta P.toCutoffParams c) (x : ℂ)).re * r := by
  obtain ⟨r, r', hr0, hrr, -, hr'⟩ :=
    bdwOf_real_mono D.toOuterTipDatum P hc d (epsPrimeOf D P c) (epsPrimeOf D P c) h0 (fun _ _ => le_rfl) h8 hx
  refine ⟨r', hr0.trans hrr, hr', ?_⟩
  unfold uProfOf h0Of
  change BDOf D P c d (x : ℂ) = (r' : ℂ) at hr'
  rw [hr', Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The concrete comb with the pair widths `ε'_k` replaced by an arbitrary sequence `e`
(`BDw P c d (epsPrime P c) = BD P c d`). -/
noncomputable def BDw (P : UpperParams) (c d : ℝ) (e : ℕ → ℝ) (b : ℂ) : ℂ :=
  blaschkeT (chi1 P.toCutoffParams c d : ℂ) b *
    ∏' j : ℕ, pairT (chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) (e (j + 2)) b

lemma BDw_epsPrime (P : UpperParams) (c d : ℝ) : BDw P c d (epsPrime P c) = BD P c d := rfl

lemma chiTilde_nn (P : CutoffParams) (c a : ℝ) : 0 ≤ chiTilde P c a := by
  unfold chiTilde tauHatInv
  split <;> exact sInf_nn _

lemma chi1_nn (P : CutoffParams) (c d : ℝ) : 0 ≤ chi1 P c d := by
  unfold chi1 tauHatInv
  exact sInf_nn _

/-- On `x > χ'_1` the value of the comb is a real number `T_{χ'_1}(x) · r ≥ 0`, and it is monotone in the widths:
`e ≤ e'` (both in `[0, 1/8]`) gives `BDw e (x) ≤ BDw e' (x)`. -/
theorem bdw_real_mono (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) (e e' : ℕ → ℝ)
    (h0 : ∀ k, 2 ≤ k → 0 ≤ e k) (hee : ∀ k, 2 ≤ k → e k ≤ e' k) (h8 : ∀ k, 2 ≤ k → e' k ≤ 1 / 8) {x : ℝ}
    (hx : chi1 P.toCutoffParams c d < x) :
    ∃ r r' : ℝ, 0 ≤ r ∧ r ≤ r' ∧ BDw P c d e (x : ℂ) = (r : ℂ) ∧ BDw P c d e' (x : ℂ) = (r' : ℂ) := by
  have hx' : UpperE1.chi1Of virasoroOuterTipDatum P.toCutoffParams c d < x := by
    rwa [UpperE1.chi1Of_virasoro]
  obtain ⟨r, r', hr0, hrr, hr, hr'⟩ := bdwOf_real_mono virasoroOuterTipDatum P hc d e e' h0 hee h8 hx'
  rw [BDwOf_virasoro P hc] at hr hr'
  exact ⟨r, r', hr0, hrr, hr, hr'⟩

/-- **Comparison of `B_D` with a comb of smaller widths** (the step "replacing the heights can only decrease `B_D(x)`" of
the proof of C12 (1)): if `0 ≤ e_k ≤ ε'_k ≤ 1/8` then on `x > χ'_1` both values are real and `BDw e (x) ≤ B_D(x)`. -/
theorem bd_ge_comparison (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) (e : ℕ → ℝ)
    (h0 : ∀ k, 2 ≤ k → 0 ≤ e k) (hle : ∀ k, 2 ≤ k → e k ≤ epsPrime P c k) (h8 : ∀ k, 2 ≤ k → epsPrime P c k ≤ 1 / 8) {x : ℝ}
    (hx : chi1 P.toCutoffParams c d < x) :
    ∃ r r' : ℝ, 0 ≤ r ∧ r ≤ r' ∧ BDw P c d e (x : ℂ) = (r : ℂ) ∧ BD P c d (x : ℂ) = (r' : ℂ) :=
  bdw_real_mono P hc d e (epsPrime P c) h0 hle h8 hx

/-- **The profile on the real axis** (`S0`): for `x > χ'_1` (and `0 ≤ ε' ≤ 1/8`) `B_D(x) = r' ≥ 0` is real and
`u(x) = Re(ℰ_δ(x)) · r'`, `u = uProf = Re h_0`, so `u e^{c'L}` is `Re ℰ_δ(x) e^{c'L(x)}` times the nonnegative real
comb value. -/
theorem uProf_eq (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) (h0 : ∀ k, 2 ≤ k → 0 ≤ epsPrime P c k)
    (h8 : ∀ k, 2 ≤ k → epsPrime P c k ≤ 1 / 8) {x : ℝ} (hx : chi1 P.toCutoffParams c d < x) :
    ∃ r : ℝ, 0 ≤ r ∧ BD P c d (x : ℂ) = (r : ℂ) ∧
      uProf P c d x = (EeExt (delta P.toCutoffParams c) (x : ℂ)).re * r := by
  obtain ⟨r, r', hr0, hrr, -, hr'⟩ := bdw_real_mono P hc d (epsPrime P c) (epsPrime P c) h0 (fun _ _ => le_rfl) h8 hx
  refine ⟨r', hr0.trans hrr, hr', ?_⟩
  unfold uProf h0Vir
  rw [← BDw_epsPrime, hr', Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.pairProd_real_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairProd_real_mono

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.bdw_real_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bdw_real_mono

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.bd_ge_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bd_ge_comparison

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.uProf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uProf_eq

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
