module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Lobe
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Chart
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Pot

/-!
# FIVE-U package E7, part 7: the continuum potential on the whole window, including the tip lobe

* `zetaD_real_lt`, `zetaD_ge`: `ζ_D(x) = zetaDReal x` for `|x| < ξ_*` and `ζ_D(x) = i y(x)` for `x ≥ ξ_*`.
* `thetaPot_unified`: for `x > 0`, `Θ(x) = -c L(x) - 2π k_tip c (max(-τ(x),0))^{3/2} + Re ΔΦ_δ(x)`
  (`x ≥ ξ_*`: `thetaPot_eq`; `0 < x ≤ ξ_*`: Paper I `langerTau_spec`, the harmonic majorant `U = -L - 2πk_tip|τ|^{3/2}`).
* `uProf_potential_all`: for `x > 0` the profile is
  `u(x) e^{c L(x)} = ‖F_δ(ζ_D(x))‖ · t(x) · r(x) · e^{-Θ(x)} · e^{-2π k_tip c (max(-τ,0))^{3/2}}`, `r ≥ 0`.
Class: proved.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Design
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.FiveTerm.UpperE2

lemma cosh_lt_sqrt_two' {x : ℝ} (hx : |x| < xiStar) : Real.cosh (π * x) < √2 := by
  rw [← cosh_pi_xiStar, Real.cosh_lt_cosh]
  have hpi := Real.pi_pos
  rw [abs_mul, abs_of_pos hpi, abs_of_pos (mul_pos hpi xiStar_pos)]
  exact mul_lt_mul_of_pos_left hx hpi

lemma sqrt_two_lt_cosh' {x : ℝ} (hx : xiStar < x) : √2 < Real.cosh (π * x) := by
  rw [← cosh_pi_xiStar, Real.cosh_lt_cosh]
  have hpi := Real.pi_pos
  rw [abs_of_pos (mul_pos hpi (lt_trans xiStar_pos hx)), abs_of_pos (mul_pos hpi xiStar_pos)]
  exact mul_lt_mul_of_pos_left hx hpi

lemma ofReal_cosh_pi' (x : ℝ) : Complex.cosh ((π : ℂ) * (x : ℂ)) = ((Real.cosh (π * x) : ℝ) : ℂ) := by
  rw [Complex.ofReal_cosh (π * x)]; push_cast; rfl

lemma zetaD_arg_eq (x : ℝ) :
    ((√2 - Complex.cosh (π * (x : ℂ))) / (√2 + Complex.cosh (π * (x : ℂ))) : ℂ) =
      (((√2 - Real.cosh (π * x)) / (√2 + Real.cosh (π * x)) : ℝ) : ℂ) := by
  rw [ofReal_cosh_pi']; push_cast; rfl

lemma zetaD_real_lt {x : ℝ} (hx : |x| < xiStar) : zetaD (x : ℂ) = (zetaDReal x : ℂ) := by
  have hc := cosh_lt_sqrt_two' hx
  have hr_pos : 0 < (√2 - Real.cosh (π * x)) / (√2 + Real.cosh (π * x)) :=
    div_pos (by linarith) (by linarith [Real.cosh_pos (π * x), Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)])
  unfold zetaD
  rw [zetaD_arg_eq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hr_pos.le]
  simp [zetaDReal, Real.sqrt_eq_rpow]

lemma zetaD_ge {x : ℝ} (hx : xiStar ≤ x) : zetaD (x : ℂ) = Complex.I * (yOfX x : ℂ) := by
  unfold zetaD
  rw [zetaD_arg_eq]
  rcases hx.eq_or_lt with h | h
  · subst h
    rw [yOfX_xiStar, cosh_pi_xiStar]; simp
  · have hc := sqrt_two_lt_cosh' h
    have hneg : (√2 - Real.cosh (π * x)) / (√2 + Real.cosh (π * x)) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by linarith [Real.cosh_pos (π * x), Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)])
    set q : ℝ := (Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2) with hq
    have hq0 : 0 < q := div_pos (by linarith) (by linarith [Real.cosh_pos (π * x), Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)])
    have hrq : (√2 - Real.cosh (π * x)) / (√2 + Real.cosh (π * x)) = -q := by
      rw [hq]; field_simp; ring
    rw [hrq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_neg,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast (neg_ne_zero.2 hq0.ne'))]
    rw [show Complex.log (-(q : ℂ)) = Complex.log (q : ℂ) + π * Complex.I from ?_]
    · rw [← Complex.ofReal_log hq0.le, add_mul, Complex.exp_add]
      have h1 : Complex.exp ((Real.log q : ℂ) * ((1 / 2 : ℝ) : ℂ)) = (Real.sqrt q : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hq0]
      have h2 : Complex.exp ((π * Complex.I) * ((1 / 2 : ℝ) : ℂ)) = Complex.I := by
        rw [show (π * Complex.I) * ((1 / 2 : ℝ) : ℂ) = (π / 2 : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I]
        have : ((π / 2 : ℂ)) = ((π / 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
      rw [h1, h2]
      unfold yOfX; rw [← hq]; ring
    · apply Complex.ext
      · simp [Complex.log_re, abs_of_pos hq0]
      · rw [Complex.log_im, show (-(q : ℂ)) = ((-q : ℝ) : ℂ) by push_cast; rfl, Complex.arg_ofReal_of_neg (by linarith)]
        simp [Complex.log_im, Complex.arg_ofReal_of_nonneg hq0.le]
/-- The harmonic majorant in the Langer chart, all `x > 0`:
`U(x) = -L(x) - 2π k_tip (max(-τ(x),0))^{3/2}`. -/
lemma majorantReal_eq_chart {x : ℝ} (hx : 0 < x) :
    majorantReal x = -(slitL x) - 2 * π * kTip * (max (-(langerTau x)) 0) ^ (3 / 2 : ℝ) := by
  rcases le_or_gt x xiStar with h | h
  · have h1 := neg_majorant_add_slitL_eq hx h
    have hτ : langerTau x ≤ 0 := by
      rcases h.eq_or_lt with he | hl
      · rw [he, langerTau_xiStar]
      · rw [langerTau_eq_of_lt hx hl]
        have : 0 ≤ (slitDeficit (xiStar - x) / (2 * π * kTip)) ^ (2 / 3 : ℝ) := Real.rpow_nonneg
          (div_nonneg (slitDeficit_pos_of_lt (by linarith) (by linarith)).le (by have := kTip_pos; positivity)) _
        linarith
    rw [abs_of_nonpos hτ] at h1
    rw [max_eq_left (by linarith)]
    linarith
  · have hid := (riesz_real_identities (c' := 1) one_pos hx.le 1 le_rfl).2.2.2.2 h.le
    have hτ : 0 < langerTau x := langerTau_pos_of_gt h
    rw [hid.1, max_eq_right (by linarith), Real.zero_rpow (by norm_num)]
    ring

/-- **The potential `Θ^{(D)}` on the whole window `x > 0`** (tip lobe included), over `D : OuterStripDatum` (`FIVE-W` U9):
`Θ^{(D)}(x) = -c L(x) - 2π k_tip c (max(-τ,0))^{3/2} + Re ΔΦ_δ^{(D)}(x)`. -/
theorem thetaPotOf_unified (D : OuterStripDatum) (P : CutoffParams) {c : ℝ} (hc : 0 < c) (hδ0 : 0 < delta P c)
    (hδ1 : delta P c < 1 / 4) {x : ℝ} (hx : 0 < x) :
    thetaPotOf D P c x = -(c * Lfun x) - c * (2 * π * kTip * (max (-(langerTau x)) 0) ^ (3 / 2 : ℝ)) +
      (D.DeltaPhi (delta P c) (x : ℂ)).re := by
  have hint1 : IntegrableOn (fun y : ℝ => rhoU y * realLogT x y) (Ioi xiStar) :=
    integrableOn_rieszU (b := (x : ℂ)) (by simp)
  have hint2 := integrableOn_dphiOf_realLogT D hδ0 hδ1 x
  have hpt : ∀ y ∈ Ioi xiStar, 2 * deriv (UpperE1.McOf D P c) y * realLogT x y =
      c * (rhoU y * realLogT x y) + (1 / π) * (deriv (D.dphi (delta P c)) y * realLogT x y) := by
    intro y hy
    rw [two_deriv_McOf D P c hy]
    have := Real.pi_pos
    field_simp
  unfold thetaPotOf
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_add (hint1.const_mul c) (hint2.const_mul (1 / π)),
    integral_const_mul, integral_const_mul]
  have hid := riesz_real_identities hc hx.le 1 le_rfl
  have h3 : ∫ y in Ioi xiStar, rhoU y * realLogT x y = majorantReal x := mul_left_cancel₀ hc.ne' hid.1
  rw [h3, majorantReal_eq_chart hx, re_DeltaPhiOf_real D hδ0 hδ1 x]
  have hL : slitL x = Lfun x := by
    unfold slitL Lfun; rw [abs_of_pos hx]
  rw [hL]
  have : ∫ y in Ioi xiStar, deriv (D.dphi (delta P c)) y * realLogT x y =
      ∫ y in Ioi xiStar, deriv (D.dphi (delta P c)) y *
        Real.log |Real.tanh (π * (x - y) / 2) * Real.tanh (π * (x + y) / 2)| :=
    setIntegral_congr_fun measurableSet_Ioi (fun y _ => by rw [realLogT_eq])
  rw [this]; ring

/-- **The potential `Θ` on the whole window `x > 0`** (tip lobe included):
`Θ(x) = -c L(x) - 2π k_tip c (max(-τ,0))^{3/2} + Re ΔΦ_δ(x)` (Virasoro instance of `thetaPotOf_unified`). -/
theorem thetaPot_unified (P : CutoffParams) {c : ℝ} (hc : 0 < c) (hδ0 : 0 < delta P c) (hδ1 : delta P c < 1 / 4)
    {x : ℝ} (hx : 0 < x) :
    thetaPot P c x = -(c * Lfun x) - c * (2 * π * kTip * (max (-(langerTau x)) 0) ^ (3 / 2 : ℝ)) +
      (DeltaPhi (delta P c) (x : ℂ)).re :=
  thetaPotOf_unified virasoroOuterStripDatum P hc hδ0 hδ1 hx

/-- `‖ℰ_δ^{(D)}(x)‖ e^{Re ΔΦ_δ(x)} = ‖F_δ^{(D)}(ζ_D(x))‖` for every `x > 0` (lobe and slit), over `D : UpperDatum`
(`ctu:strip`; the datum fields `hEeExt_modulus` and `hEeExt_modulus_lobe`). -/
lemma EeExt_modulus_allOf (D : UpperDatum) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) {x : ℝ} (hx : 0 < x) :
    ‖D.EeExt δ (x : ℂ)‖ * Real.exp (D.toOuterStripDatum.DeltaPhi δ (x : ℂ)).re =
      ‖fDelta D.Gout δ (zetaD (x : ℂ))‖ := by
  rcases le_or_gt xiStar x with h | h
  · rw [zetaD_ge h]; exact D.hEeExt_modulus hδ0 hδ1 h
  · have habs : |x| < xiStar := by rw [abs_of_pos hx]; exact h
    rw [zetaD_real_lt habs]; exact D.hEeExt_modulus_lobe hδ0 hδ1 habs

/-- `‖ℰ_δ(x)‖ e^{Re ΔΦ_δ(x)} = ‖F_δ(ζ_D(x))‖` for every `x > 0` (lobe and slit). -/
lemma EeExt_modulus_all {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) {x : ℝ} (hx : 0 < x) :
    ‖EeExt δ (x : ℂ)‖ * Real.exp (DeltaPhi δ (x : ℂ)).re = ‖fDelta Gout δ (zetaD (x : ℂ))‖ :=
  EeExt_modulus_allOf virasoroUpperDatum hδ0 hδ1 hx

/-- **E7.4: the profile in potential form on the whole window `x > 0`.**  With `t = firstFac`, `r ≥ 0` the real pair product,
`u(x) e^{cL(x)} = ‖F_δ(ζ_D(x))‖ · (t r) · exp(-Θ(x) - c · 2π k_tip (max(-τ,0))^{3/2})`. -/
theorem uProf_potential_all (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) (h0 : ∀ k, 2 ≤ k → 0 ≤ epsPrime P c k)
    (h8 : ∀ k, 2 ≤ k → epsPrime P c k ≤ 1 / 8) (hδ0 : 0 < delta P.toCutoffParams c)
    (hδ1 : delta P.toCutoffParams c < 1 / 4) {x : ℝ} (hx : 0 < x) :
    ∃ r : ℝ, 0 ≤ r ∧ BD P c d (x : ℂ) = ((firstFac P.toCutoffParams c d x * r : ℝ) : ℂ) ∧
      uProf P c d x * Real.exp (c * Lfun x) =
        ‖fDelta Gout (delta P.toCutoffParams c) (zetaD (x : ℂ))‖ * (firstFac P.toCutoffParams c d x * r) *
          Real.exp (-thetaPot P.toCutoffParams c x -
            c * (2 * π * kTip * (max (-(langerTau x)) 0) ^ (3 / 2 : ℝ))) := by
  obtain ⟨r, hr0, hBD, hu⟩ := uProf_eq_all P hc d h0 h8 x
  refine ⟨r, hr0, hBD, ?_⟩
  obtain ⟨hpos, him⟩ := EeExt_real_pos hδ0 hδ1 x
  have hmod := EeExt_modulus_all hδ0 hδ1 hx
  have hnorm : ‖EeExt (delta P.toCutoffParams c) (x : ℂ)‖ = (EeExt (delta P.toCutoffParams c) (x : ℂ)).re := by
    have : EeExt (delta P.toCutoffParams c) (x : ℂ) = (((EeExt (delta P.toCutoffParams c) (x : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [him])
    conv_lhs => rw [this]
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
  rw [thetaPot_unified P.toCutoffParams hc hδ0 hδ1 hx, hu]
  rw [hnorm] at hmod
  have hexp : Real.exp (-(-(c * Lfun x) - c * (2 * π * kTip * (max (-(langerTau x)) 0) ^ (3 / 2 : ℝ)) +
      (DeltaPhi (delta P.toCutoffParams c) (x : ℂ)).re) - c * (2 * π * kTip * (max (-(langerTau x)) 0) ^ (3 / 2 : ℝ))) =
      Real.exp (c * Lfun x) * Real.exp (-(DeltaPhi (delta P.toCutoffParams c) (x : ℂ)).re) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, ← hmod]
  have : Real.exp ((DeltaPhi (delta P.toCutoffParams c) (x : ℂ)).re) *
      Real.exp (-(DeltaPhi (delta P.toCutoffParams c) (x : ℂ)).re) = 1 := by
    rw [← Real.exp_add]; simp
  calc (EeExt (delta P.toCutoffParams c) (x : ℂ)).re * (firstFac P.toCutoffParams c d x * r) * Real.exp (c * Lfun x)
      = (EeExt (delta P.toCutoffParams c) (x : ℂ)).re * (firstFac P.toCutoffParams c d x * r) *
          Real.exp (c * Lfun x) * 1 := by ring
    _ = _ := by rw [← this]; ring

/-- **E7.4 over `D : UpperDatum`: the profile in potential form on the whole window `x > 0`** (`FIVE-W` U9).  With `t = firstFacOf`,
`r ≥ 0` the real pair product, `u^{(D)}(x) e^{cL(x)} = ‖F_δ^{(D)}(ζ_D(x))‖ · (t r) · exp(-Θ^{(D)}(x) - c · 2π k_tip (max(-τ,0))^{3/2})`. -/
theorem uProfOf_potential_all (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ)
    (h0 : ∀ k, 2 ≤ k → 0 ≤ epsPrimeOf D P c k) (h8 : ∀ k, 2 ≤ k → epsPrimeOf D P c k ≤ 1 / 8)
    (hδ0 : 0 < delta P.toCutoffParams c) (hδ1 : delta P.toCutoffParams c < 1 / 4) {x : ℝ} (hx : 0 < x) :
    ∃ r : ℝ, 0 ≤ r ∧ BDOf D P c d (x : ℂ) = ((firstFacOf D.toOuterTipDatum P.toCutoffParams c d x * r : ℝ) : ℂ) ∧
      uProfOf D P c d x * Real.exp (c * Lfun x) =
        ‖fDelta D.Gout (delta P.toCutoffParams c) (zetaD (x : ℂ))‖ *
          (firstFacOf D.toOuterTipDatum P.toCutoffParams c d x * r) *
          Real.exp (-thetaPotOf D.toOuterStripDatum P.toCutoffParams c x -
            c * (2 * π * kTip * (max (-(langerTau x)) 0) ^ (3 / 2 : ℝ))) := by
  obtain ⟨r, hr0, hBD, hu⟩ := uProfOf_eq_all D P hc d h0 h8 x
  refine ⟨r, hr0, hBD, ?_⟩
  obtain ⟨hpos, him⟩ := D.hEeExt_real hδ0 hδ1 x
  have hmod := EeExt_modulus_allOf D hδ0 hδ1 hx
  have hnorm : ‖D.EeExt (delta P.toCutoffParams c) (x : ℂ)‖ = (D.EeExt (delta P.toCutoffParams c) (x : ℂ)).re := by
    have : D.EeExt (delta P.toCutoffParams c) (x : ℂ) = (((D.EeExt (delta P.toCutoffParams c) (x : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [him])
    conv_lhs => rw [this]
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
  rw [thetaPotOf_unified D.toOuterStripDatum P.toCutoffParams hc hδ0 hδ1 hx, hu]
  rw [hnorm] at hmod
  have hexp : Real.exp (-(-(c * Lfun x) - c * (2 * π * kTip * (max (-(langerTau x)) 0) ^ (3 / 2 : ℝ)) +
      (D.toOuterStripDatum.DeltaPhi (delta P.toCutoffParams c) (x : ℂ)).re) -
        c * (2 * π * kTip * (max (-(langerTau x)) 0) ^ (3 / 2 : ℝ))) =
      Real.exp (c * Lfun x) * Real.exp (-(D.toOuterStripDatum.DeltaPhi (delta P.toCutoffParams c) (x : ℂ)).re) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, ← hmod]
  have : Real.exp ((D.toOuterStripDatum.DeltaPhi (delta P.toCutoffParams c) (x : ℂ)).re) *
      Real.exp (-(D.toOuterStripDatum.DeltaPhi (delta P.toCutoffParams c) (x : ℂ)).re) = 1 := by
    rw [← Real.exp_add]; simp
  calc (D.EeExt (delta P.toCutoffParams c) (x : ℂ)).re *
        (firstFacOf D.toOuterTipDatum P.toCutoffParams c d x * r) * Real.exp (c * Lfun x)
      = (D.EeExt (delta P.toCutoffParams c) (x : ℂ)).re * (firstFacOf D.toOuterTipDatum P.toCutoffParams c d x * r) *
          Real.exp (c * Lfun x) * 1 := by ring
    _ = _ := by rw [← this]; ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.uProfOf_potential_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uProfOf_potential_all

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.thetaPotOf_unified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thetaPotOf_unified

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.uProf_potential_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uProf_potential_all

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.thetaPot_unified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thetaPot_unified

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
