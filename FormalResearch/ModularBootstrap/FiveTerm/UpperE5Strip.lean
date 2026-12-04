module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Real
public import FormalResearch.ModularBootstrap.FiveTerm.UpperMainInputs
public import FormalResearch.ModularBootstrap.FiveTerm.OuterS3Ext
public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatum
public import FormalResearch.ModularBootstrap.Upper.Membership.Vacuum
public import FormalResearch.ModularBootstrap.Upper.Hankel.EdgeRepresentation

/-!
# FIVE-U package E5, strip continuation of `h_0 = ℰ_δ B_D` (Lemma C11 (3), `cts:upper-design`)

`h_0 = ℰ_δ B_D` is holomorphic on `|Im b| < 1/2` and continuous on `|Im b| ≤ 1/2`: `ℰ_δ = EeExt δ` is holomorphic on
`|Im b| < 1/2 + η_δ` (`differentiableOn_EeExt`, `0 < δ < 1/10`) and `B_D` on `|Im b| < 7/8` (`bd_strip`, from the
physical-width bound `|ε'_k| ≤ 1/8` of `E1`).  `h_0` is even and real on `ℝ`.  Hence `H0 = h_0` is a
`StripContinuation c' (envProfile c' h_0)` (`h0Vir_stripContinuation`).  Class: proved.
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real

local notation "xO" => FormalResearch.ModularBootstrap.Upper.Membership.xOf

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE5

open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Design
  FormalResearch.ModularBootstrap.Upper.Positivity FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.Upper.Membership
  FormalResearch.ModularBootstrap.Upper.Hankel

/-! ### 1. General-weight datum strip continuation and `EdgeHankelHyp` (`D : UpperDatum`) -/

private lemma dphiOf_div_bound (D : OuterStripDatum) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ x : ℝ, xiStar ≤ x → |D.dphi δ x / (2 * π)| ≤ M := by
  obtain ⟨C, hC, _, _, _, _, L, hL⟩ := outerS2Of D
  refine ⟨(C + |L| + π / 2) / (2 * π), by positivity, fun δ x hx => ?_⟩
  rcases hx.eq_or_lt with rfl | hx
  · have hd0 : D.dphi δ xiStar = 0 := by
      unfold OuterStripDatum.dphi OuterStripDatum.thetaOutX
      rw [tauOfX_xiStar, D.thetaOutT_zero, yOfX_xiStar]
      simp
    rw [hd0, zero_div, abs_zero]
    positivity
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

private lemma chiShOf_set_nonempty (D : OuterStripDatum) {P : CutoffParams} {c a M : ℝ} (hc : 0 < c)
    (hM : 0 ≤ M) (ha : 1 / 4 ≤ a)
    (hbound : ∀ x : ℝ, xiStar ≤ x → |D.dphi (delta P c) x / (2 * π)| ≤ M) :
    {x : ℝ | xiStar ≤ x ∧ a - 1 / 4 ≤ UpperE1.McOf D P c x}.Nonempty := by
  have hindex : 1 / 4 ≤ a + M := by linarith only [ha, hM]
  obtain ⟨hx, hN⟩ := chiQuantile_spec hc hindex
  refine ⟨chiQuantile c (a + M), hx, ?_⟩
  unfold UpperE1.McOf
  linarith only [hN, (abs_le.mp (hbound _ hx)).1]

private lemma chiQuantile_le_chiShOf (D : OuterStripDatum) {P : CutoffParams} {c a j M : ℝ} (hc : 0 < c)
    (hM : 0 ≤ M) (hj : 1 / 4 ≤ j) (ha : j + M ≤ a)
    (hbound : ∀ x : ℝ, xiStar ≤ x → |D.dphi (delta P c) x / (2 * π)| ≤ M) :
    chiQuantile c j ≤ UpperE1.chiShOf D P c a := by
  unfold UpperE1.chiShOf
  apply le_csInf (chiShOf_set_nonempty D hc hM (by linarith only [hj, ha, hM]) hbound)
  rintro x ⟨hx, hcross⟩
  obtain ⟨hq, hN⟩ := chiQuantile_spec hc hj
  apply le_of_not_gt
  intro hlt
  have hstrict : c * cumulN x < c * cumulN (chiQuantile c j) :=
    mul_lt_mul_of_pos_left (cumulN_strictMonoOn hx hq hlt) hc
  unfold UpperE1.McOf at hcross
  linarith only [hcross, ha, hN, hstrict, (abs_le.mp (hbound x hx)).2]

lemma chiTildeOf_nonneg (D : OuterTipDatum) (P : CutoffParams) (c a : ℝ) :
    0 ≤ UpperE1.chiTildeOf D P c a := by
  have hInf (f : ℝ → Prop) : 0 ≤ sInf {x : ℝ | xiStar ≤ x ∧ f x} :=
    Real.sInf_nonneg fun _ hx => xiStar_pos.le.trans hx.1
  unfold UpperE1.chiTildeOf
  split <;> exact hInf _

/-- Exponential summability of the tapered sites `chiTildeOf D` for any `D : OuterTipDatum` and `c > 0`. -/
theorem summable_exp_neg_pi_chiTildeOf (D : OuterTipDatum) (P : CutoffParams) {c : ℝ} (hc : 0 < c) :
    Summable (fun j : ℕ => Real.exp (-(π * UpperE1.chiTildeOf D P c ((j + 2 : ℕ) : ℝ)))) := by
  obtain ⟨M, hM, hbound⟩ := dphiOf_div_bound D.toOuterStripDatum
  obtain ⟨N, hN⟩ := exists_nat_gt (max M (2 * (Nsplit P c : ℝ)))
  apply (summable_nat_add_iff N).mp
  refine (summable_exp_neg_pi_chiQuantile hc 1).of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    (fun j => ?_)
  have h₁ : M ≤ (N : ℝ) := (le_max_left _ _).trans hN.le
  have h₂ : 2 * (Nsplit P c : ℝ) < ((j + N + 2 : ℕ) : ℝ) := by
    push_cast
    linarith only [(le_max_right M (2 * (Nsplit P c : ℝ))).trans_lt hN,
      Nat.cast_nonneg (α := ℝ) j]
  simp only [UpperE1.chiTildeOf, ite_eq_right (not_le.mpr h₂)]
  simp only [← neg_mul]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr Real.pi_pos.le)
  have hindex : ((1 + 1 + j : ℕ) : ℝ) = ((j + 2 : ℕ) : ℝ) := by congr 1; omega
  rw [hindex]
  refine chiQuantile_le_chiShOf D.toOuterStripDatum hc hM ?_ ?_ (hbound (delta P c))
  · push_cast; linarith only [Nat.cast_nonneg (α := ℝ) j]
  · push_cast; linarith only [h₁]

/-- Locally uniform convergence of the `BDOf D` pair product on `|Im b| < 7/8`. -/
theorem bdOf_pair_hasProdLocallyUniformlyOn (D : UpperDatum) {P : UpperParams} {c : ℝ} (hc : 0 < c)
    (hw : ∀ k : ℕ, 2 ≤ k → |epsPrimeOf D P c k| ≤ 1 / 8) :
    HasProdLocallyUniformlyOn
      (fun j b => pairT (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((j + 2 : ℕ) : ℝ))
        (epsPrimeOf D P c (j + 2)) b)
      (fun b => ∏' j, pairT (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((j + 2 : ℕ) : ℝ))
        (epsPrimeOf D P c (j + 2)) b) {b : ℂ | |b.im| < 7 / 8} :=
  comb_pairProd_hasProdLocallyUniformlyOn
    (fun j => UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((j + 2 : ℕ) : ℝ))
    (fun j => epsPrimeOf D P c (j + 2))
    (fun _ => chiTildeOf_nonneg ..)
    (fun j => hw (j + 2) (by omega))
    (by simpa only [neg_mul] using summable_exp_neg_pi_chiTildeOf D.toOuterTipDatum P.toCutoffParams hc)

/-- Holomorphy on `|Im b| < 7/8` and unit bound on `|Im b| ≤ 1/2` for `BDOf D`. -/
theorem bdOf_strip (D : UpperDatum) {P : UpperParams} {c d : ℝ} (hc : 0 < c)
    (hw : ∀ k : ℕ, 2 ≤ k → |epsPrimeOf D P c k| ≤ 1 / 8) :
    DifferentiableOn ℂ (BDOf D P c d) {b : ℂ | |b.im| < 7 / 8} ∧
      ∀ b : ℂ, |b.im| ≤ 1 / 2 → ‖BDOf D P c d b‖ ≤ 1 := by
  let χ (j : ℕ) := UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((j + 2 : ℕ) : ℝ)
  let ε (j : ℕ) := epsPrimeOf D P c (j + 2)
  have hχ : ∀ j, 0 ≤ χ j := fun _ => chiTildeOf_nonneg ..
  have hε : ∀ j, |ε j| ≤ 1 / 8 := fun j => hw (j + 2) (by omega)
  have hs : Summable (fun j => Real.exp (-π * χ j)) := by
    simpa only [χ, neg_mul] using summable_exp_neg_pi_chiTildeOf D.toOuterTipDatum P.toCutoffParams hc
  constructor
  · unfold BDOf
    refine DifferentiableOn.mul (fun b hb => ?_) (comb_pairProd_differentiableOn χ ε hχ hε hs)
    refine (differentiableAt_blaschkeT ?_).differentiableWithinAt
    simpa only [ofReal_im, abs_zero, add_zero] using
      (show |b.im| < 7 / 8 from hb).trans (by norm_num : (7 : ℝ) / 8 < 1)
  · intro b hb
    unfold BDOf
    rw [norm_mul]
    exact (mul_le_mul (norm_blaschkeT_real_le_one _ hb)
      (comb_pairProd_norm_le_one χ ε hχ hε hs hb) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

lemma bdOf_neg (D : UpperDatum) (P : UpperParams) (c d : ℝ) (b : ℂ) :
    BDOf D P c d (-b) = BDOf D P c d b := by
  simp only [BDOf, blaschkeT_neg_b, pairT_neg]

lemma bdOf_real (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ)
    (hw : ∀ k : ℕ, 2 ≤ k → |epsPrimeOf D P c k| ≤ 1 / 8) (x : ℝ) :
    (BDOf D P c d (x : ℂ)).im = 0 := by
  obtain ⟨r, -, hr, -⟩ := UpperE6.pairProd_real
    (fun j => UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((j + 2 : ℕ) : ℝ))
    (fun j => epsPrimeOf D P c (j + 2))
    (fun _ => chiTildeOf_nonneg ..) (fun j => hw (j + 2) (by omega))
    (by simpa only [neg_mul] using summable_exp_neg_pi_chiTildeOf D.toOuterTipDatum P.toCutoffParams hc) x
  have h : BDOf D P c d (x : ℂ) =
      (((Real.tanh (π * (x - UpperE1.chi1Of D.toOuterTipDatum P.toCutoffParams c d) / 2) *
        Real.tanh (π * (x + UpperE1.chi1Of D.toOuterTipDatum P.toCutoffParams c d) / 2)) * r : ℝ) : ℂ) := by
    unfold BDOf
    rw [blaschkeT_ofReal_eq, hr]
    push_cast; ring
  rw [h]; exact Complex.ofReal_im _

lemma h0Of_neg (D : UpperDatum) (P : UpperParams) (c d : ℝ) {δ : ℝ} (hδ : δ = delta P.toCutoffParams c)
    (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (b : ℂ) : h0Of D P c d (-b) = h0Of D P c d b := by
  unfold h0Of
  rw [bdOf_neg, ← hδ, D.hEeExt_neg hδ0 hδ4]

lemma h0Of_real (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ)
    (hδ0 : 0 < delta P.toCutoffParams c) (hδ4 : delta P.toCutoffParams c < 1 / 4)
    (hw : ∀ k : ℕ, 2 ≤ k → |epsPrimeOf D P c k| ≤ 1 / 8) (x : ℝ) :
    (h0Of D P c d (x : ℂ)).im = 0 := by
  unfold h0Of
  rw [Complex.mul_im, bdOf_real D P hc d hw x, (D.hEeExt_real hδ0 hδ4 x).2]
  ring

/-- **Strip continuation of `h_0^{(D)}`** (`StripContinuation`, `cts:upper-design` (3), `ctu:upper-transfer`):
holomorphic on `|Im b| < 1/2`, continuous on `|Im b| ≤ 1/2`, and matching `envProfile c (h0Of D P c d)` on `ℝ`. -/
theorem h0Of_stripContinuation (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ)
    (hδ0 : 0 < delta P.toCutoffParams c) (hδ1 : delta P.toCutoffParams c < 1 / 10)
    (hw : ∀ k : ℕ, 2 ≤ k → |epsPrimeOf D P c k| ≤ 1 / 8) :
    StripContinuation c (envProfile c (h0Of D P c d)) (h0Of D P c d) := by
  have hδ4 : delta P.toCutoffParams c < 1 / 4 := by linarith
  have heta := (etaDelta_mem hδ0 hδ4).1
  have hE := D.hEeExt_diff hδ0 hδ1
  have hB := (bdOf_strip D (d := d) hc hw).1
  have hdiff : ∀ S : Set ℂ, (∀ b ∈ S, |b.im| < 1 / 2 + etaDelta (delta P.toCutoffParams c) ∧ |b.im| < 7 / 8) →
      DifferentiableOn ℂ (h0Of D P c d) S := fun S hS =>
    (hE.mono fun b hb => (hS b hb).1).mul (hB.mono fun b hb => (hS b hb).2)
  have hab : ∀ b : ℝ, h0Of D P c d (b : ℂ) = ((envProfile c (h0Of D P c d) (c * b ^ 2 / 3) : ℝ) : ℂ) := by
    intro b
    have hx : xO c (c * b ^ 2 / 3) = |b| := by
      rw [← sq_abs b]; exact xOf_comp hc (abs_nonneg b)
    have hev : h0Of D P c d ((|b| : ℝ) : ℂ) = h0Of D P c d (b : ℂ) := by
      rcases abs_choice b with h | h
      · rw [h]
      · rw [h, Complex.ofReal_neg, h0Of_neg D P c d rfl hδ0 hδ4]
    unfold envProfile
    rw [hx, hev]
    exact Complex.ext (by simp) (by simp [h0Of_real D P hc d hδ0 hδ4 hw b])
  exact ⟨(hdiff _ fun b hb => ⟨by have : |b.im| ≤ 1 / 2 := hb; linarith,
      by have : |b.im| ≤ 1 / 2 := hb; linarith⟩).continuousOn,
    hdiff _ fun b hb => ⟨by have : |b.im| < 1 / 2 := hb; linarith,
      by have : |b.im| < 1 / 2 := hb; linarith⟩, hab⟩

/-- The profile `h = envProfile c (h0Of D P c d)` is continuous on `[0, ∞)`. -/
theorem envProfileOf_continuousOn (D : UpperDatum) (P : UpperParams) {c : ℝ} (d : ℝ)
    (hS : StripContinuation c (envProfile c (h0Of D P c d)) (h0Of D P c d)) :
    ContinuousOn (envProfile c (h0Of D P c d)) (Ici 0) := by
  unfold envProfile
  refine Complex.continuous_re.comp_continuousOn (hS.cont.comp
    (Complex.continuous_ofReal.comp (continuousOn_xOf c)).continuousOn (fun t _ => ?_))
  show |((xO c t : ℝ) : ℂ).im| ≤ 1 / 2
  simp

/-- **`EdgeHankelHyp` (`SD_H`) for `h0Of D P c d`** (`cts:regI-vdC`, `ctu:strip`): for every `D : UpperDatum`,
`h0Of D P c d` satisfies `EdgeHankelHyp` with decay rate `2π` and constant `C_E δ^{-1/2}`. -/
theorem h0Of_edgeHankelHyp (D : UpperDatum) :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 10 ∧ 0 < C ∧
      ∀ (P : UpperParams) (c d : ℝ), 0 < c →
        0 < delta P.toCutoffParams c → delta P.toCutoffParams c < δ₀ →
        (∀ k : ℕ, 2 ≤ k → |epsPrimeOf D P c k| ≤ 1 / 8) →
        EdgeHankelHyp (h0Of D P c d) (2 * π) (C * (delta P.toCutoffParams c) ^ (-(1 : ℝ) / 2)) := by
  obtain ⟨δ₀, C, hδ₀, hsmall, hC, hbound⟩ := D.hEeExt_strip_le
  refine ⟨δ₀, C, hδ₀, hsmall, hC, fun P c d hc hpos hlt hw => ?_⟩
  let δ := delta P.toCutoffParams c
  have hδ10 : δ < 1 / 10 := hlt.trans hsmall
  have hδ4 : δ < 1 / 4 := hδ10.trans (by norm_num)
  have hη : 0 < etaDelta δ := (etaDelta_mem hpos hδ4).1
  obtain ⟨hBD, hBDbound⟩ := bdOf_strip D (P := P) (d := d) hc hw
  have hd (b : ℂ) (hb : |b.im| ≤ 1 / 2) : DifferentiableAt ℂ (h0Of D P c d) b := by
    have hEopen : IsOpen {z : ℂ | |z.im| < 1 / 2 + etaDelta δ} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    have hBopen : IsOpen {z : ℂ | |z.im| < 7 / 8} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    have hE : |b.im| < 1 / 2 + etaDelta δ := by linarith only [hb, hη]
    exact ((D.hEeExt_diff hpos hδ10).differentiableAt (hEopen.mem_nhds hE)).mul
      (hBD.differentiableAt (hBopen.mem_nhds (hb.trans_lt (by norm_num))))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    exact h0Of_neg D P c d rfl hpos hδ4 r
  · intro b hb
    exact (hd b (by rw [abs_of_nonneg hb.1.le]; exact hb.2.le)).differentiableWithinAt
  · intro b hb
    exact (hd b (by rw [abs_of_nonneg hb.1]; exact hb.2)).continuousAt.continuousWithinAt
  · intro b hb₀ hb₁
    have hb : |b.im| ≤ 1 / 2 := by rwa [abs_of_nonneg hb₀]
    unfold h0Of
    rw [norm_mul]
    calc ‖D.EeExt δ b‖ * ‖BDOf D P c d b‖
        ≤ ‖D.EeExt δ b‖ := mul_le_of_le_one_right (norm_nonneg _) (hBDbound b hb)
      _ ≤ C * δ ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * π) * |b.re|) := hbound δ hpos hlt b hb

/-! ### 2. Virasoro specialisations (exact original signatures preserved) -/

/-- `B_D` is real on the real axis. -/
lemma bd_real (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ)
    (hw : ∀ k : ℕ, 2 ≤ k → |epsPrime P c k| ≤ 1 / 8) (x : ℝ) :
    (BD P c d (x : ℂ)).im = 0 := by
  obtain ⟨r, -, hr, -⟩ := UpperE6.pairProd_real
    (fun j => chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) (fun j => epsPrime P c (j + 2))
    (fun _ => UpperE6.chiTilde_nn ..) (fun j => hw (j + 2) (by omega))
    (by simpa only [neg_mul] using summable_exp_neg_pi_chiTilde P.toCutoffParams hc) x
  have h : BD P c d (x : ℂ) =
      (((Real.tanh (π * (x - chi1 P.toCutoffParams c d) / 2) *
        Real.tanh (π * (x + chi1 P.toCutoffParams c d) / 2)) * r : ℝ) : ℂ) := by
    unfold BD
    rw [blaschkeT_ofReal_eq]
    rw [hr]; push_cast; ring
  rw [h]; exact Complex.ofReal_im _

/-- `h_0` is even. -/
lemma h0Vir_neg (P : UpperParams) (c d : ℝ) {δ : ℝ} (hδ : δ = delta P.toCutoffParams c) (hδ0 : 0 < δ)
    (hδ4 : δ < 1 / 4) (b : ℂ) : h0Vir P c d (-b) = h0Vir P c d b := by
  unfold h0Vir
  rw [bd_neg, ← hδ, EeExt_neg hδ0 hδ4]

/-- `h_0` is real on `ℝ`. -/
lemma h0Vir_real (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) (hδ0 : 0 < delta P.toCutoffParams c)
    (hδ4 : delta P.toCutoffParams c < 1 / 4)
    (hw : ∀ k : ℕ, 2 ≤ k → |epsPrime P c k| ≤ 1 / 8) (x : ℝ) :
    (h0Vir P c d (x : ℂ)).im = 0 := by
  unfold h0Vir
  rw [Complex.mul_im, bd_real P hc d hw x, (EeExt_real_pos hδ0 hδ4 x).2]
  ring

/-- **Strip continuation of `h_0`** (`StripContinuation`): `h_0` is continuous on `|Im b| ≤ 1/2`, holomorphic on
`|Im b| < 1/2`, and equals `h(c' b²/3)` on `ℝ`, where `h = envProfile c' h_0`. -/
theorem h0Vir_stripContinuation (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ)
    (hδ0 : 0 < delta P.toCutoffParams c) (hδ1 : delta P.toCutoffParams c < 1 / 10)
    (hw : ∀ k : ℕ, 2 ≤ k → |epsPrime P c k| ≤ 1 / 8) :
    StripContinuation c (envProfile c (h0Vir P c d)) (h0Vir P c d) := by
  have hδ4 : delta P.toCutoffParams c < 1 / 4 := by linarith
  have heta := (etaDelta_mem hδ0 hδ4).1
  have hE := differentiableOn_EeExt hδ0 hδ1
  have hB := (bd_strip (d := d) hc hw).1
  have hdiff : ∀ S : Set ℂ, (∀ b ∈ S, |b.im| < 1 / 2 + etaDelta (delta P.toCutoffParams c) ∧ |b.im| < 7 / 8) →
      DifferentiableOn ℂ (h0Vir P c d) S := fun S hS =>
    (hE.mono fun b hb => (hS b hb).1).mul (hB.mono fun b hb => (hS b hb).2)
  have hab : ∀ b : ℝ, h0Vir P c d (b : ℂ) = ((envProfile c (h0Vir P c d) (c * b ^ 2 / 3) : ℝ) : ℂ) := by
    intro b
    have hx : xO c (c * b ^ 2 / 3) = |b| := by
      rw [← sq_abs b]; exact xOf_comp hc (abs_nonneg b)
    have hev : h0Vir P c d ((|b| : ℝ) : ℂ) = h0Vir P c d (b : ℂ) := by
      rcases abs_choice b with h | h
      · rw [h]
      · rw [h, Complex.ofReal_neg, h0Vir_neg P c d rfl hδ0 hδ4]
    unfold envProfile
    rw [hx, hev]
    exact Complex.ext (by simp) (by simp [h0Vir_real P hc d hδ0 hδ4 hw b])
  exact ⟨(hdiff _ fun b hb => ⟨by have : |b.im| ≤ 1 / 2 := hb; linarith,
      by have : |b.im| ≤ 1 / 2 := hb; linarith⟩).continuousOn,
    hdiff _ fun b hb => ⟨by have : |b.im| < 1 / 2 := hb; linarith,
      by have : |b.im| < 1 / 2 := hb; linarith⟩, hab⟩

/-- The profile `h = envProfile c' h_0` is continuous on `[0, ∞)`. -/
theorem envProfile_continuousOn (P : UpperParams) {c : ℝ} (d : ℝ)
    (hS : StripContinuation c (envProfile c (h0Vir P c d)) (h0Vir P c d)) :
    ContinuousOn (envProfile c (h0Vir P c d)) (Ici 0) := by
  unfold envProfile
  refine Complex.continuous_re.comp_continuousOn (hS.cont.comp
    (Complex.continuous_ofReal.comp (continuousOn_xOf c)).continuousOn (fun t _ => ?_))
  show |((xO c t : ℝ) : ℂ).im| ≤ 1 / 2
  simp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE5.h0Of_stripContinuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h0Of_stripContinuation

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE5.h0Of_edgeHankelHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h0Of_edgeHankelHyp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE5.h0Vir_stripContinuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h0Vir_stripContinuation

end FormalResearch.ModularBootstrap.FiveTerm.UpperE5
