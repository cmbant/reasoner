module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Clause1
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Shell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuHankel
public import FormalResearch.ModularBootstrap.FiveTerm.LowerEdgeHankel
public import FormalResearch.ModularBootstrap.Bessel.VSeries

/-!
# `E3`, second clause: integrability of `ĥ_0 V` on the band `t ≥ t(x_split)` (`cts:SDV-upper`)

`|ĥ_0(c'x²/3) V(c'x²/3)| ≤ 2 hankelAmp (1 + |e|) ≤ K e^{-2πx}` for `x ≥ x_split` (clause 1 and `V ≤ 2 e^{c'L}`), and
`e^{-2π √(3t/c')} ≤ C t^{-2}`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.Upper.Hankel FormalResearch.ModularBootstrap.Upper.Membership
  FormalResearch.ModularBootstrap.Mixtures FormalResearch.ModularBootstrap.Crossing

/-- `0 ≤ V(c' x²/3) ≤ 2 e^{c' L(x)}` for `c' ≥ 24`. -/
lemma Vker_le {c x : ℝ} (hc : 24 ≤ c) (hx : 0 ≤ x) :
    0 ≤ Vker c (c * x ^ 2 / 3) ∧ Vker c (c * x ^ 2 / 3) ≤ 2 * Real.exp (c * Lfun x) := by
  have hc0 : 0 < c := by linarith
  have ha : (2 : ℝ) ≤ c / 12 := by linarith
  have ht0 : 0 ≤ c * x ^ 2 / 3 := by positivity
  have hV : Vker c (c * x ^ 2 / 3) = Bessel.besselV (c / 12) (c * x ^ 2 / 3) := by
    unfold Vker
    rw [Mixtures.ofProblem_cardyV]
    exact Integration.virasoro_cardyV_eq_besselV ha ht0
  have hge := Bessel.besselV_ge ha ht0
  have hle := Bessel.besselV_le_two_mul (a := c / 12) ht0
  have hK : Bessel.besselK (c / 12) (c * x ^ 2 / 3) ≤ Real.exp (c * (2 * π / 3) * x) := by
    have := kernelK_le_exp_slit hc0 hx
    rwa [Integration.kernelK_one_eq_besselK (by positivity)] at this
  refine ⟨?_, ?_⟩
  · rw [hV]
    refine le_trans (by positivity) hge
  · rw [hV]
    have hL : c * Lfun x = c * (2 * π / 3) * x := by unfold Lfun; ring
    rw [hL]
    linarith only [hle, hK]

/-- The Cardy weight is continuous. -/
lemma continuous_Vker (c : ℝ) : Continuous (Vker c) := srcVir.continuous_cardyV (c / 12)

/-- The radial lift of the envelope profile is integrable (from the edge-Hankel hypotheses). -/
lemma lift_integrable {P : UpperParams} {c d a C : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hSD : EdgeHankelHyp (h0Vir P c d) a C) :
    Integrable (radialLift 1 (envProfile c (h0Vir P c d))) := by
  have hcont : ContinuousOn (envProfile c (h0Vir P c d)) (Ici 0) := by
    refine Complex.continuous_re.comp_continuousOn (hSD.cont.comp
      (Complex.continuous_ofReal.comp (continuousOn_xOf c)).continuousOn ?_)
    exact fun t _ => by simp
  rw [integrable_radialLift_iff (by norm_num : 1 ≤ (1 : ℕ))]
  simp only [Nat.sub_self, pow_zero, one_mul]
  have hi := (integrableOn_xpow_exp hc ha 0).const_mul C
  simp only [pow_zero, one_mul] at hi
  refine hi.mono' ((hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  have hh := hSD.decay ((Upper.Membership.xOf c t : ℝ) : ℂ) (by simp) (by simp)
  simpa only [Real.norm_eq_abs, envProfile, ofReal_re, abs_of_nonneg (xOf_nonneg c t)] using
    (Complex.abs_re_le_norm _).trans hh

/-- An exponentially decaying continuous function of `x = √(3t/c')` is integrable on `[c' x_s²/3, ∞)`. -/
lemma integrableOn_of_exp_bound {c xs K : ℝ} {f : ℝ → ℝ} (hc : 0 < c) (hxs : 0 < xs) (hK : 0 ≤ K)
    (hcont : ContinuousOn f (Ici 0))
    (hb : ∀ x : ℝ, xs ≤ x → |f (c * x ^ 2 / 3)| ≤ K * Real.exp (-(2 * π * x))) :
    IntegrableOn f (Ici (c / 3 * xs ^ 2)) := by
  have hts : 0 < c / 3 * xs ^ 2 := by positivity
  have hpi := Real.pi_pos
  set M : ℝ := K * (24 * c ^ 2 / (9 * (2 * π) ^ 4)) with hM
  have hg : IntegrableOn (fun t : ℝ => M * t ^ (-2 : ℝ)) (Ici (c / 3 * xs ^ 2)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hts).const_mul M
  refine hg.mono' ((hcont.mono (fun t ht => le_trans hts.le ht)).aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have ht0 : 0 < t := lt_of_lt_of_le hts ht
  set x : ℝ := Real.sqrt (3 * t / c) with hx
  have hx2 : x ^ 2 = 3 * t / c := Real.sq_sqrt (by positivity)
  have hxx : c * x ^ 2 / 3 = t := by rw [hx2]; field_simp
  have hxs' : xs ≤ x := by
    rw [hx]
    apply Real.le_sqrt_of_sq_le
    have ht' : c / 3 * xs ^ 2 ≤ t := ht
    rw [le_div_iff₀ hc]
    nlinarith only [ht']
  have hx0 : 0 < x := lt_of_lt_of_le hxs hxs'
  have h1 := hb x hxs'
  rw [hxx] at h1
  rw [Real.norm_eq_abs]
  refine h1.trans ?_
  -- `e^{-y} ≤ 24 / y^4`
  have hy : 0 < 2 * π * x := by positivity
  have h4 := Real.pow_div_factorial_le_exp (2 * π * x) hy.le 4
  have hexp : Real.exp (-(2 * π * x)) ≤ 24 / (2 * π * x) ^ 4 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have : (2 * π * x) ^ 4 / ((Nat.factorial 4 : ℕ) : ℝ) ≤ Real.exp (2 * π * x) := h4
    norm_num [Nat.factorial] at this
    linarith
  have hx4 : x ^ 4 = 9 * t ^ 2 / c ^ 2 := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2]; field_simp; norm_num
  have e2 : 24 / (2 * π * x) ^ 4 = (24 * c ^ 2 / (9 * (2 * π) ^ 4)) * t ^ (-2 : ℝ) := by
    rw [mul_pow, hx4, Real.rpow_neg ht0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  calc K * Real.exp (-(2 * π * x)) ≤ K * (24 / (2 * π * x) ^ 4) := mul_le_mul_of_nonneg_left hexp hK
    _ = M * t ^ (-2 : ℝ) := by rw [e2, hM]; ring

/-- **`E3`, second clause** (`cts:SDV-upper`): `ĥ_0 V` is integrable on `[t(x_split), ∞)`.  Class: proved from `E1`, `E2`. -/
theorem e3_clause2 (h₁ : E1) (h₂ : E2) :
    UniformEst fun _ _ P c d =>
      IntegrableOn (fun t => hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t * Vker c t)
        (Ici (c / 3 * xsplit P.toCutoffParams c ^ 2)) := by
  have hlift : UniformEst fun _ _ P c d => Integrable (radialLift 1 (envProfile c (h0Vir P c d))) := by
    refine (h0Vir_edgeHankelHyp_of_e1 h₁).imp ⟨1, fun rs C P c d hc1 h => ?_⟩
    obtain ⟨hc0, -, -, hSD⟩ := h
    exact lift_integrable hc0 (by positivity) hSD
  refine ((e3_clause1 h₁ h₂).and hlift
    (fun rs C C' P c d hc hC hCC h => E3Clause1.mono hc hC hCC h) (fun _ _ _ _ _ _ _ _ _ h => h)).imp ⟨24, ?_⟩
  rintro rs C P c d hc ⟨⟨⟨θ, e, he⟩, ⟨Cd, hCd, hdec⟩, hxs⟩, hint⟩
  have hc0 : 0 < c := by linarith
  have hint' : Integrable (radialLift srcVir.w (envProfile c (h0Vir P c d))) := hint
  have hcontH : ContinuousOn (hankelTransform srcVir.w (envProfile c (h0Vir P c d))) (Ici 0) :=
    continuousOn_hankelTransform (by norm_num [srcVir]) hint'
  have hxs0 : 0 < xsplit P.toCutoffParams c := lt_trans xiStar_pos hxs
  refine integrableOn_of_exp_bound (K := 2 * Cd * (1 + |C|)) hc0 hxs0 (by positivity)
    (hcontH.mul (continuous_Vker c).continuousOn) fun x hx => ?_
  obtain ⟨-, -, h3, h4⟩ := he x hx
  obtain ⟨hA0, hA1⟩ := hdec x hx
  obtain ⟨hV0, hV1⟩ := Vker_le hc (hxs0.le.trans hx)
  have hE : 0 < Real.exp (c * Lfun x) := Real.exp_pos _
  have he1 : |e x| ≤ |C| := by
    refine h4.trans ?_
    have hc1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    calc C * c⁻¹ ≤ |C| * c⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self C) (inv_nonneg.mpr hc0.le)
      _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left hc1 (abs_nonneg C)
      _ = |C| := mul_one _
  have h3' : hankelTransform srcVir.w (envProfile c (h0Vir P c d)) (c * x ^ 2 / 3) * Real.exp (c * Lfun x) =
      hankelAmp (delta P.toCutoffParams c) x *
        (Real.cos (2 * π * Mc P.toCutoffParams c x + π / 2 + DphiPh (delta P.toCutoffParams c) x + θ x) + e x) := h3
  set H := hankelTransform srcVir.w (envProfile c (h0Vir P c d)) (c * x ^ 2 / 3) with hH
  set A := hankelAmp (delta P.toCutoffParams c) x with hA
  have hcos : |Real.cos (2 * π * Mc P.toCutoffParams c x + π / 2 + DphiPh (delta P.toCutoffParams c) x + θ x) + e x| ≤
      1 + |C| :=
    (abs_add_le _ _).trans (add_le_add (Real.abs_cos_le_one _) he1)
  have hHE : |H| * Real.exp (c * Lfun x) ≤ A * (1 + |C|) := by
    have habs : |H| * Real.exp (c * Lfun x) = |H * Real.exp (c * Lfun x)| := by
      rw [abs_mul, abs_of_pos hE]
    rw [habs, h3', abs_mul, abs_of_nonneg hA0]
    exact mul_le_mul_of_nonneg_left hcos hA0
  calc |H * Vker c (c * x ^ 2 / 3)| = |H| * Vker c (c * x ^ 2 / 3) := by rw [abs_mul, abs_of_nonneg hV0]
    _ ≤ |H| * (2 * Real.exp (c * Lfun x)) := mul_le_mul_of_nonneg_left hV1 (abs_nonneg _)
    _ = 2 * (|H| * Real.exp (c * Lfun x)) := by ring
    _ ≤ 2 * (A * (1 + |C|)) := by linarith
    _ ≤ 2 * ((Cd * Real.exp (-(2 * π * x))) * (1 + |C|)) := by
        have : A * (1 + |C|) ≤ (Cd * Real.exp (-(2 * π * x))) * (1 + |C|) :=
          mul_le_mul_of_nonneg_right hA1 (by positivity)
        linarith
    _ = 2 * Cd * (1 + |C|) * Real.exp (-(2 * π * x)) := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE3.e3_clause2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.UpperE3.e3_clause2

/-! ### General-weight second clause (`D : UpperDatum`) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-- General-weight Cardy weight is continuous (`Crossing.continuous_cardyV`). -/
lemma continuous_VkerOf (D : UpperDatum) (c : ℝ) : Continuous (VkerOf D c) :=
  Crossing.continuous_cardyV D.prob (c / 12)

/-- Polynomial-exponential absorption `(2x)^p e^{-2πx} ≤ ((2/π)^p · p!) e^{-πx}` for `x ≥ 0`. -/
lemma pow_two_mul_exp_neg_two_pi_le (p : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (2 * x) ^ p * Real.exp (-(2 * π * x)) ≤
      ((2 / π) ^ p * (p.factorial : ℝ)) * Real.exp (-(π * x)) := by
  have hpi := Real.pi_pos
  have hfac := Real.pow_div_factorial_le_exp (π * x) (by positivity) p
  rw [div_le_iff₀ (by positivity)] at hfac
  have e1 : (2 * x) ^ p = (2 / π) ^ p * (π * x) ^ p := by
    rw [← mul_pow]; congr 1; field_simp
  have e2 : Real.exp (π * x) * Real.exp (-(2 * π * x)) = Real.exp (-(π * x)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (2 * x) ^ p * Real.exp (-(2 * π * x))
      = (2 / π) ^ p * (π * x) ^ p * Real.exp (-(2 * π * x)) := by rw [e1]
    _ ≤ (2 / π) ^ p * (Real.exp (π * x) * (p.factorial : ℝ)) * Real.exp (-(2 * π * x)) := by gcongr
    _ = ((2 / π) ^ p * (p.factorial : ℝ)) * (Real.exp (π * x) * Real.exp (-(2 * π * x))) := by ring
    _ = ((2 / π) ^ p * (p.factorial : ℝ)) * Real.exp (-(π * x)) := by rw [e2]

/-- A continuous function of `t = c x²/3` decaying as `K e^{-πx}` is integrable on `[c xs²/3, ∞)`. -/
lemma integrableOn_of_exp_pi_bound {c xs K : ℝ} {f : ℝ → ℝ} (hc : 0 < c) (hxs : 0 < xs) (hK : 0 ≤ K)
    (hcont : ContinuousOn f (Ici 0))
    (hb : ∀ x : ℝ, xs ≤ x → |f (c * x ^ 2 / 3)| ≤ K * Real.exp (-(π * x))) :
    IntegrableOn f (Ici (c / 3 * xs ^ 2)) := by
  have hts : 0 < c / 3 * xs ^ 2 := by positivity
  have hpi := Real.pi_pos
  set M : ℝ := K * (24 * c ^ 2 / (9 * π ^ 4)) with hM
  have hg : IntegrableOn (fun t : ℝ => M * t ^ (-2 : ℝ)) (Ici (c / 3 * xs ^ 2)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hts).const_mul M
  refine hg.mono' ((hcont.mono (fun t ht => le_trans hts.le ht)).aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have ht0 : 0 < t := lt_of_lt_of_le hts ht
  set x : ℝ := Real.sqrt (3 * t / c) with hx
  have hx2 : x ^ 2 = 3 * t / c := Real.sq_sqrt (by positivity)
  have hxx : c * x ^ 2 / 3 = t := by rw [hx2]; field_simp
  have hxs' : xs ≤ x := by
    rw [hx]
    apply Real.le_sqrt_of_sq_le
    have ht' : c / 3 * xs ^ 2 ≤ t := ht
    rw [le_div_iff₀ hc]; nlinarith only [ht']
  have hx0 : 0 < x := lt_of_lt_of_le hxs hxs'
  have h1 := hb x hxs'
  rw [hxx] at h1
  rw [Real.norm_eq_abs]
  refine h1.trans ?_
  have hy : 0 < π * x := by positivity
  have h4 := Real.pow_div_factorial_le_exp (π * x) hy.le 4
  have hexp : Real.exp (-(π * x)) ≤ 24 / (π * x) ^ 4 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have : (π * x) ^ 4 / ((Nat.factorial 4 : ℕ) : ℝ) ≤ Real.exp (π * x) := h4
    norm_num [Nat.factorial] at this
    linarith
  have hx4 : x ^ 4 = 9 * t ^ 2 / c ^ 2 := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2]; field_simp; norm_num
  have e2 : 24 / (π * x) ^ 4 = (24 * c ^ 2 / (9 * π ^ 4)) * t ^ (-2 : ℝ) := by
    rw [mul_pow, hx4, Real.rpow_neg ht0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  calc K * Real.exp (-(π * x)) ≤ K * (24 / (π * x) ^ 4) := mul_le_mul_of_nonneg_left hexp hK
    _ = M * t ^ (-2 : ℝ) := by rw [e2, hM]; ring

/-- Shell radial-lift integrability for `h0Of D` from `E1Of D`. -/
lemma lift_integrableOf_of_e1 (D : UpperDatum) (h₁ : UpperE1.E1Of D) :
    UniformEst fun _ _ P c d =>
      Integrable (radialLift D.prob.w (envProfile c (h0Of D P c d))) := by
  obtain ⟨δ₀, Csd, hδ₀, hδ₀10, _, hSDall⟩ := UpperE5.h0Of_edgeHankelHyp D
  obtain ⟨r, hr, h1⟩ := h₁
  refine ⟨r, hr, fun rs hrs hsr => ?_⟩
  obtain ⟨R, hR, h1⟩ := h1 rs hrs hsr
  refine ⟨R, hR, fun P₀ hP₀ => ?_⟩
  obtain ⟨_, _, h1⟩ := h1 P₀ hP₀
  refine ⟨1, le_rfl, fun P hP hPR Dom hDom => ?_⟩
  obtain ⟨c₁, h1⟩ := h1 P hP hPR Dom hDom
  obtain ⟨c₂, hc₂⟩ := eventually_atTop.mp ((tendsto_K_log_div (K := P.Kδ)).eventually
    (gt_mem_nhds hδ₀))
  refine ⟨max (max c₁ c₂) 2, fun c hc d hd => ?_⟩
  have hc1 : c₁ ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hc2 : c₂ ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc_two : 2 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hδK : delta P.toCutoffParams c = P.Kδ * Real.log c / c := by
    unfold delta; rw [Real.rpow_neg_one]; field_simp
  have hlog : 0 < Real.log c := Real.log_pos (by linarith)
  have hδpos : 0 < delta P.toCutoffParams c := by
    rw [hδK]; exact div_pos (mul_pos P.Kδ_pos hlog) hc0
  have hδlt : delta P.toCutoffParams c < δ₀ := by rw [hδK]; exact hc₂ c hc2
  have hδ4 : delta P.toCutoffParams c < 1 / 4 := (hδlt.trans hδ₀10).trans (by norm_num)
  obtain ⟨_, _, _, _, _, _, _, _, hw, _, _, _⟩ := h1 c hc1 d hd
  have hwidth (k : ℕ) (hk : 2 ≤ k) : |epsPrimeOf D P c k| ≤ 1 / 8 := by
    obtain ⟨_, _, hnn, hle, _⟩ := hw k hk
    rwa [abs_of_nonneg hnn]
  have hSD := hSDall P c d hc0 hδpos hδlt hwidth
  exact (UpperE9.hhatOf_facts D hc0 (by positivity) hδpos hδ4 hwidth hSD).2.2.1

/-- **`E3`, second clause at general weight** (`cts:SDV-upper`, `ctu:upper-transfer`):
`ĥ_0^{(D)} V^{(D)}` is integrable on `[t(x_split^{(D)}), ∞)`. -/
theorem e3_clause2Of (D : UpperDatum) (h₁ : UpperE1.E1Of D) (h₂ : UpperE2.E2Of D) :
    UniformEst fun _ _ P c d =>
      IntegrableOn (fun t => hankelTransform D.prob.w (envProfile c (h0Of D P c d)) t * VkerOf D c t)
        (Ici (c / 3 * UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c ^ 2)) := by
  have hlift := lift_integrableOf_of_e1 D h₁
  refine ((e3_clause1Of D h₁ h₂).and hlift
    (fun rs C C' P c d hc hC hCC h => E3Clause1Of.mono hc hC hCC h) (fun _ _ _ _ _ _ _ _ _ h => h)).imp
    ⟨max 1 (12 * D.prob.totalShift), ?_⟩
  rintro rs C P c d hc ⟨⟨⟨θ, e, he⟩, ⟨Cd, hCd, hdec⟩, hxs⟩, hint⟩
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hcontH : ContinuousOn (hankelTransform D.prob.w (envProfile c (h0Of D P c d))) (Ici 0) :=
    continuousOn_hankelTransform D.prob.hw hint
  have hxs0 : 0 < UpperE1.xsplitOf D.toOuterTipDatum P.toCutoffParams c := lt_trans xiStar_pos hxs
  set p : ℕ := D.prob.w - 1 with hp
  set Cp : ℝ := (2 / π) ^ p * (p.factorial : ℝ) with hCp
  have hCp0 : 0 ≤ Cp := by rw [hCp]; positivity
  refine integrableOn_of_exp_pi_bound (K := Cd * (1 + |C|) * Cp) hc0 hxs0 (by positivity)
    (hcontH.mul (continuous_VkerOf D c).continuousOn) fun x hx => ?_
  obtain ⟨-, -, h3, h4⟩ := he x hx
  obtain ⟨hA0, hA1⟩ := hdec x hx
  have hx0 : 0 ≤ x := hxs0.le.trans hx
  obtain ⟨hV0, hV1⟩ := UpperE9.VkerOf_bounds D.prob hc hx0
  have hE : 0 < Real.exp (c * Lfun x) := Real.exp_pos _
  have he1 : |e x| ≤ |C| := by
    refine h4.trans ?_
    have hcinv : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
    calc C * c⁻¹ ≤ |C| * c⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self C) (inv_nonneg.mpr hc0.le)
      _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left hcinv (abs_nonneg C)
      _ = |C| := mul_one _
  set H := hankelTransform D.prob.w (envProfile c (h0Of D P c d)) (c * x ^ 2 / 3) with hH
  set A := hankelAmpOf D (delta P.toCutoffParams c) x with hA
  have hcos : |Real.cos (2 * π * UpperE1.McOf D.toOuterStripDatum P.toCutoffParams c x + π / 2 +
      DphiPh (delta P.toCutoffParams c) x + θ x) + e x| ≤ 1 + |C| :=
    (abs_add_le _ _).trans (add_le_add (Real.abs_cos_le_one _) he1)
  have hHE : |H| * Real.exp (c * Lfun x) ≤ A * (1 + |C|) := by
    have habs : |H| * Real.exp (c * Lfun x) = |H * Real.exp (c * Lfun x)| := by
      rw [abs_mul, abs_of_pos hE]
    rw [habs]
    change |hhatProfOf D P c d x * Real.exp (c * Lfun x)| ≤ A * (1 + |C|)
    rw [h3, abs_mul, abs_of_nonneg hA0]
    exact mul_le_mul_of_nonneg_left hcos hA0
  have hV0' : 0 ≤ VkerOf D c (c * x ^ 2 / 3) := hV0
  have hV1' : VkerOf D c (c * x ^ 2 / 3) ≤ (2 * x) ^ p * Real.exp (c * Lfun x) := hV1
  have habs_p := pow_two_mul_exp_neg_two_pi_le p hx0
  calc |H * VkerOf D c (c * x ^ 2 / 3)| = |H| * VkerOf D c (c * x ^ 2 / 3) := by
          rw [abs_mul, abs_of_nonneg hV0']
    _ ≤ |H| * ((2 * x) ^ p * Real.exp (c * Lfun x)) := mul_le_mul_of_nonneg_left hV1' (abs_nonneg _)
    _ = (2 * x) ^ p * (|H| * Real.exp (c * Lfun x)) := by ring
    _ ≤ (2 * x) ^ p * (A * (1 + |C|)) := mul_le_mul_of_nonneg_left hHE (by positivity)
    _ ≤ (2 * x) ^ p * ((Cd * Real.exp (-(2 * π * x))) * (1 + |C|)) := by
          have : A * (1 + |C|) ≤ (Cd * Real.exp (-(2 * π * x))) * (1 + |C|) :=
            mul_le_mul_of_nonneg_right hA1 (by positivity)
          exact mul_le_mul_of_nonneg_left this (by positivity)
    _ = Cd * (1 + |C|) * ((2 * x) ^ p * Real.exp (-(2 * π * x))) := by ring
    _ ≤ Cd * (1 + |C|) * (Cp * Real.exp (-(π * x))) :=
          mul_le_mul_of_nonneg_left habs_p (by positivity)
    _ = Cd * (1 + |C|) * Cp * Real.exp (-(π * x)) := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE3.e3_clause2Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.UpperE3.e3_clause2Of

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
