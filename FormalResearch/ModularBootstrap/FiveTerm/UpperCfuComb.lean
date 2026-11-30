module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates
public import FormalResearch.ModularBootstrap.Upper.Saddle.EdgePhaseZero
public import FormalResearch.ModularBootstrap.Upper.Hankel.EdgeRepresentation
public import FormalResearch.ModularBootstrap.Upper.Membership.HankelTransform
public import FormalResearch.ModularBootstrap.Upper.Design.DesignCombProps

/-!
# The logarithmic comb input in Region I

C11 (2), `cts:regI-vdC`: extract the holomorphic residual from `E2` and
retain its edge derivative bound and its exact sign under conjugation.
-/

@[expose] public section

open Complex Set Metric MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Saddle

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
open OuterStrip

local notation "N" => bandUpper (1 / 8)
local notation "b₀" => (Complex.I / 2)

private lemma upper_band_open : IsOpen N :=
  isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const

private lemma upper_band_preconnected : IsPreconnected N := by
  have h : N = {z : ℂ | (3 / 8 : ℝ) < z.im} ∩ {z : ℂ | z.im < 5 / 8} := by
    ext b
    simp only [bandUpper, mem_ofPred_eq, mem_inter_iff, abs_lt]
    constructor <;> intro hb <;> constructor <;> linarith only [hb.1, hb.2]
  rw [h]
  exact ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)).isPreconnected

private lemma upper_band_sub_mid : N ⊆ combNMid := by
  intro b hb
  exact lt_trans hb (by norm_num : (1 / 8 : ℝ) < 17 / 64)

private lemma upper_band_sub_strip : N ⊆ imStrip := fun _ hb =>
  band_sub_strip (lt_trans hb (by norm_num : (1 / 8 : ℝ) < 1 / 4))

private lemma upper_band_edge (v : ℝ) : (v : ℂ) + b₀ ∈ N := by
  change |((v : ℂ) + b₀).im - 1 / 2| < 1 / 8
  norm_num [Complex.add_im]

private lemma phiY_eq_phiZeta_on_upper_band {y : ℝ} (hy : 0 < y) :
    Set.EqOn (phiY y) (phiZeta (y : ℂ)) N := by
  have h₁ (b : ℂ) (hb : b ∈ N) := hasDerivAt_phiY (y := y) (upper_band_sub_strip hb)
  have hy' : (y : ℂ) ∈ combZOpen := by
    constructor
    · change (-1 / 4 : ℝ) < y
      linarith only [hy]
    · simp
  have h₂ (b : ℂ) (hb : b ∈ N) := hasDerivAt_phiZeta_b
    (combNMid_subset_combNOpen (upper_band_sub_mid hb)) hy'
  refine upper_band_open.eqOn_of_deriv_eq upper_band_preconnected
    (fun b hb => (h₁ b hb).differentiableAt.differentiableWithinAt)
    (fun b hb => (h₂ b hb).differentiableAt.differentiableWithinAt) ?_ (by simpa using upper_band_edge 0) ?_
  · intro b hb
    rw [(h₁ b hb).deriv, (h₂ b hb).deriv]
    unfold phiYDeriv sinhKernel
    ring
  · rw [phiZeta_half_I]
    simp [phiY]

private lemma eqOn_upper_Phi0 : Set.EqOn Phi0 edgePhi0Blaschke N := by
  intro b hb
  unfold Phi0 edgePhi0Blaschke
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  rw [phiY_eq_phiZeta_on_upper_band (xiStar_pos.trans hy) hb]

private lemma differentiableOn_upper_Phi0 : DifferentiableOn ℂ Phi0 N :=
  (edgePhi0Blaschke_differentiableOn.mono upper_band_sub_mid).congr eqOn_upper_Phi0

/-- C11 (2), `cts:regI-vdC`: the edge phase after Hankel conjugation is the
lower dual phase `phiDual`. This uses the same phase that is put into exact
cubic form by `virV`. The constant `e^{-c L(x)}` is omitted on both sides. -/
theorem upperCfu_conj_phase (v x : ℝ) :
    starRingEnd ℂ (Phi0 ((v : ℂ) + b₀) + Complex.I * ((4 * π / 3 * x * v : ℝ) : ℂ)) =
      Complex.I * (phiDual v x : ℂ) := by
  have h₀ : Phi0 b₀ = 0 := by simp [Phi0, phiY]
  have hDeriv (u : ℝ) :
      HasDerivAt (fun t : ℝ => Phi0 ((t : ℂ) + b₀))
        (-(4 * (π : ℂ) * Complex.I / 3) * (edgeF u : ℂ)) u := by
    have hu := upper_band_edge u
    have hd := (differentiableOn_upper_Phi0 _ hu).differentiableAt (upper_band_open.mem_nhds hu)
    have he : deriv Phi0 ((u : ℂ) + b₀) = deriv edgePhi0Blaschke ((u : ℂ) + b₀) :=
      Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (upper_band_open.mem_nhds hu) eqOn_upper_Phi0)
    have hd' : HasDerivAt Phi0 (-(4 * (π : ℂ) * Complex.I / 3) * (edgeF u : ℂ))
        ((u : ℂ) + b₀) := by
      rw [← edgePhi0Blaschke_deriv_edge, ← he]
      exact hd.hasDerivAt
    have hline : HasDerivAt (fun z : ℂ => z + b₀) 1 (u : ℂ) := (hasDerivAt_id _).add_const _
    simpa only [mul_one, Function.comp_def] using (hd'.comp (u : ℂ) hline).comp_ofReal
  have hF : Continuous (fun u : ℝ => (edgeF u : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr
      fun u => (hasDerivAt_edgeF u).continuousAt)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := v)
    (fun u _ => hDeriv u) ((continuous_const.mul hF).intervalIntegrable 0 v)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    ofReal_zero, zero_add, h₀, sub_zero] at hi
  rw [← hi]
  simp only [map_add, map_mul, map_neg, map_div₀, map_ofNat, conj_ofReal, conj_I]
  unfold phiDual
  have hf' : Continuous edgeF := continuous_iff_continuousAt.mpr
    fun u => (hasDerivAt_edgeF u).continuousAt
  rw [intervalIntegral.integral_sub (hf'.intervalIntegrable 0 v) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  push_cast
  ring

private lemma upper_comb_edge_norm {C : ℝ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F N) (hF₀ : F b₀ = 0)
    (hbound : ∀ v : ℝ, ‖deriv F ((v : ℂ) + b₀)‖ ≤ C) (v : ℝ) :
    ‖F ((v : ℂ) + b₀)‖ ≤ C * |v| := by
  have hd (u : ℝ) : HasDerivAt (fun t : ℝ => F ((t : ℂ) + b₀))
      (deriv F ((u : ℂ) + b₀)) u := by
    have hu := (hF _ (upper_band_edge u)).differentiableAt
      (upper_band_open.mem_nhds (upper_band_edge u))
    have hline : HasDerivAt (fun z : ℂ => z + b₀) 1 (u : ℂ) := (hasDerivAt_id _).add_const _
    simpa only [mul_one, Function.comp_def] using (hu.hasDerivAt.comp (u : ℂ) hline).comp_ofReal
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hd t).differentiableAt)
    (fun t _ => (hd t).deriv ▸ hbound t) (mem_univ 0) (mem_univ v)
  simpa only [ofReal_zero, zero_add, hF₀, sub_zero, Real.norm_eq_abs] using h

/-- C11 (2), `cts:regI-vdC`: `E2` gives the holomorphic residual comb
factor with its exact exponential factorisation and a first-order estimate
along the edge. The final identity records the sign after Hankel conjugation.
This is the comb input to the upper CFU amplitude construction. -/
theorem upperCfu_comb_of_e2 (h : E2) :
    UniformEst fun _ C P c d =>
      let δ := delta P.toCutoffParams c
      0 < δ → δ < 1 / 4 → ∃ F : ℂ → ℂ,
        DifferentiableOn ℂ F N ∧ F b₀ = 0 ∧
        (∀ b ∈ N, BD P c d b = -Complex.exp
          ((c : ℂ) * Phi0 b + DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b + F b)) ∧
        (∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 →
          ‖F b‖ ≤ C * lam c ∧ ‖deriv F b‖ ≤ C * lam c ∧
            ‖deriv (deriv F) b‖ ≤ C * lam c) ∧
        (∀ v : ℝ, let b := (v : ℂ) + b₀
          ‖F b‖ ≤ C * lam c * |v| ∧
            starRingEnd ℂ (Complex.exp (F b)) = Complex.exp (-F b)) := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hr, fun rs hrs hsr => ?_⟩
  obtain ⟨R, hR, h⟩ := h rs hrs hsr
  refine ⟨R, hR, fun P₀ hP₀ => ?_⟩
  obtain ⟨C, hC, h⟩ := h P₀ hP₀
  refine ⟨C, hC, fun P hP hR D hD => ?_⟩
  obtain ⟨c₀, h⟩ := h P hP hR D hD
  refine ⟨c₀, fun c hc d hd hδ hδ' => ?_⟩
  obtain ⟨L, hL, hexp, _, _, hbound, hz, hre⟩ := h c hc d hd
  let δ := delta P.toCutoffParams c
  let F (b : ℂ) := L b - (c : ℂ) * Phi0 b - DeltaPhi δ b -
    ((π : ℂ) * Complex.I - (3 / 2 : ℂ) * phiY xiStar b)
  have hF : DifferentiableOn ℂ F N := by
    have hΔ := (differentiableOn_DeltaPhi_imStrip hδ hδ').mono upper_band_sub_strip
    have hφ : DifferentiableOn ℂ (phiY xiStar) N := fun _ hb =>
      (hasDerivAt_phiY (upper_band_sub_strip hb)).differentiableAt.differentiableWithinAt
    exact ((hL.sub (differentiableOn_upper_Phi0.const_mul (c : ℂ))).sub hΔ).sub
      ((differentiableOn_const (c := (π : ℂ) * I)).sub (hφ.const_mul (3 / 2)))
  refine ⟨F, hF, hz, ?_, fun b hb => (hbound b hb).2.2.2, ?_⟩
  · intro b hb
    rw [← hexp b hb, ← Complex.exp_add_pi_mul_I]
    congr 1
    dsimp [F]
    ring
  · intro v
    have hbd (u : ℝ) : ‖deriv F ((u : ℂ) + b₀)‖ ≤ C * lam c :=
      (hbound _ (by norm_num [Complex.add_im])).2.2.2.2.1
    refine ⟨upper_comb_edge_norm hF hz hbd v, ?_⟩
    rw [← Complex.exp_conj]
    congr 1
    apply Complex.ext
    · simpa only [conj_re, neg_re] using show (F ((v : ℂ) + b₀)).re =
          -(F ((v : ℂ) + b₀)).re by rw [show (F ((v : ℂ) + b₀)).re = 0 from hre v, neg_zero]
    · simp only [conj_im, neg_im]

open FormalResearch.ModularBootstrap.Upper.Hankel
open FormalResearch.ModularBootstrap.Upper.Membership FormalResearch.ModularBootstrap.Crossing

private lemma upperCfu_h0_real {P : UpperParams} {c d : ℝ}
    (hδ₀ : 0 < delta P.toCutoffParams c) (hδ₁ : delta P.toCutoffParams c < 1 / 4) (u : ℝ) :
    ((h0Vir P c d (u : ℂ)).re : ℂ) = h0Vir P c d (u : ℂ) := by
  have hBD : starRingEnd ℂ (BD P c d (u : ℂ)) = BD P c d (u : ℂ) := by
    have hge : Topology.IsClosedEmbedding (starRingEnd ℂ) :=
      Complex.conjLIE.toHomeomorph.isClosedEmbedding
    unfold BD
    rw [map_mul, Topology.IsClosedEmbedding.map_tprod _ hge, ← blaschkeT_conj, conj_ofReal, conj_ofReal]
    congr 1
    exact tprod_congr (fun j => by
      rw [← Upper.Design.pairT_conj, conj_ofReal])
  have hE := (EeExt_real_pos hδ₀ hδ₁ u).2
  apply Complex.ext
  · simp
  · change (0 : ℝ) = (EeExt (delta P.toCutoffParams c) ↑u * BD P c d ↑u).im
    have hc := congrArg Complex.im hBD
    simp only [conj_im] at hc
    rw [Complex.mul_im, hE]
    have hbi : (BD P c d (u : ℂ)).im = 0 := by linarith only [hc]
    rw [hbi, mul_zero, zero_mul, add_zero]

private lemma upperCfu_half_prefactor {k : ℝ} (hk : 0 < k) {b : ℂ} (hb : 0 < b.im) :
    (2 / ((π : ℂ) * ((k : ℂ) * b))) ^ (1 / 2 : ℂ) * b =
      (Real.sqrt (2 / (π * k)) : ℝ) * b ^ (1 / 2 : ℂ) := by
  have hr : 0 < 2 / (π * k) := by positivity
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  have hb' : b ≠ 0 := by intro h; simp [h] at hb
  have he : 2 / ((π : ℂ) * ((k : ℂ) * b)) = ((2 / (π * k) : ℝ) : ℂ) * b⁻¹ := by
    push_cast
    field_simp
  have hpower : (b ^ (1 / 2 : ℂ)) ^ 2 = b := by
    simpa only [one_div] using Complex.cpow_ofNat_inv_pow b 2
  rw [he, Complex.mul_cpow (by
    rw [Complex.arg_ofReal_of_nonneg hr.le, zero_add]
    exact Complex.arg_mem_Ioc _), Complex.inv_cpow _ _ (arg_ne_pi_of_im_pos hb),
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hr.le,
    ← Real.sqrt_eq_rpow]
  have hpow_ne : b ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num) |>.mpr hb'
  have hcancel : (b ^ (1 / 2 : ℂ))⁻¹ * b = b ^ (1 / 2 : ℂ) := by
    nth_rewrite 2 [← hpower]
    rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hpow_ne, one_mul]
  rw [mul_assoc, ← show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, hcancel]

/-- C11 (2), `cts:regI-vdC`: exact initial Region-I Hankel identity after
comb factorisation and conjugation, conditional on the standard strip
hypotheses of SD_H.
The edge factorisation is supplied by `upperCfu_comb_of_e2`. -/
theorem upperCfu_hankel_of_edgeHyp {P : UpperParams} {c d x a C : ℝ}
    (hc : 0 < c) (hx : 0 < x) (ha : 0 < a)
    (hδ₀ : 0 < delta P.toCutoffParams c) (hδ₁ : delta P.toCutoffParams c < 1 / 4)
    (hSD : EdgeHankelHyp (h0Vir P c d) a C)
    {F : ℂ → ℂ}
    (hB : ∀ b ∈ N, BD P c d b = -Complex.exp
      ((c : ℂ) * Phi0 b + DeltaPhi (delta P.toCutoffParams c) b - (3 / 2 : ℂ) * phiY xiStar b + F b)) :
    let k := 4 * π * c * x / 3
    let δ := delta P.toCutoffParams c
    ((-hhatProf P c d x * Real.exp (c * Lfun x) : ℝ) : ℂ) =
      (Real.sqrt (2 * c / (3 * x)) : ℝ) * Complex.exp ((π : ℂ) * I / 4) *
        ∫ v : ℝ, let b := (v : ℂ) + b₀
          starRingEnd ℂ (EeExt δ b *
            Complex.exp (DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b + F b) *
            b ^ (1 / 2 : ℂ) * (1 + hankelEps ((k : ℂ) * b))) *
          Complex.exp (I * ((c * phiDual v x : ℝ) : ℂ)) := by
  intro k δ
  have hk : 0 < k := by dsimp [k]; positivity
  have hcont : ContinuousOn (envProfile c (h0Vir P c d)) (Ici 0) := by
    refine Complex.continuous_re.comp_continuousOn (hSD.cont.comp
      (Complex.continuous_ofReal.comp (continuousOn_xOf c)).continuousOn ?_)
    exact fun t _ => by simp
  have hint : Integrable (radialLift 1 (envProfile c (h0Vir P c d))) := by
    rw [integrable_radialLift_iff (by norm_num : 1 ≤ (1 : ℕ))]
    simp only [Nat.sub_self, pow_zero, one_mul]
    have hi := (integrableOn_xpow_exp hc ha 0).const_mul C
    simp only [pow_zero, one_mul] at hi
    refine hi.mono' ((hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hh := hSD.decay ((Upper.Membership.xOf c t : ℝ) : ℂ) (by simp) (by simp)
    simpa only [Real.norm_eq_abs, envProfile, ofReal_re, abs_of_nonneg (xOf_nonneg c t)] using
      (Complex.abs_re_le_norm _).trans hh
  have heq := hankelTransform_one_eq_edgeHankel hc
    (h₀ := h0Vir P c d) (u := envProfile c (h0Vir P c d))
    (fun s _ => (upperCfu_h0_real hδ₀ hδ₁ _).symm) hcont hint
    (show 0 < c * x ^ 2 / 3 by positivity)
  have hhat : (hhatProf P c d x : ℂ) = edgeHankel c (h0Vir P c d) (c * x ^ 2 / 3) := heq.symm
  let S (v : ℝ) : ℂ :=
    let b := (v : ℂ) + b₀
    EeExt δ b * Complex.exp (DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b + F b) *
      b ^ (1 / 2 : ℂ) * (1 + hankelEps ((k : ℂ) * b))
  let phase (v : ℝ) : ℂ := (c : ℂ) * (Phi0 ((v : ℂ) + b₀) + I * ((4 * π / 3 * x * v : ℝ) : ℂ))
  let pref : ℝ := Real.sqrt (2 / (π * k))
  let e0 : ℂ := Complex.exp (-(c * Lfun x : ℝ) - (π : ℂ) * I / 4)
  have hpref : (2 * π * c / 3 : ℝ) * pref = Real.sqrt (2 * c / (3 * x)) := by
    have hL : 0 ≤ (2 * π * c / 3 : ℝ) * pref := by positivity
    have hR : 0 ≤ Real.sqrt (2 * c / (3 * x)) := Real.sqrt_nonneg _
    have hsq : ((2 * π * c / 3 : ℝ) * pref) ^ 2 = (Real.sqrt (2 * c / (3 * x))) ^ 2 := by
      rw [mul_pow, show pref ^ 2 = 2 / (π * k) from Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
      dsimp [k]
      field_simp [Real.pi_ne_zero, hc.ne', hx.ne']
      ring
    nlinarith only [hsq, hL, hR]
  have hintegrand (v : ℝ) :
      let b := (v : ℂ) + b₀
      h0Vir P c d b * hankel0 ((k : ℂ) * b) * b =
        -((pref : ℂ) * e0) * (S v * Complex.exp (phase v)) := by
    intro b
    have hb : 0 < b.im := by simp [b]
    have hkb : 0 < ((k : ℂ) * b).im := by
      simpa only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] using (mul_pos hk hb)
    have hpf := upperCfu_half_prefactor hk hb
    have harg : I * (((k : ℂ) * b) - (π : ℂ) / 4) =
        (-(c * Lfun x : ℝ) - (π : ℂ) * I / 4) +
        (c : ℂ) * (I * ((4 * π / 3 * x * v : ℝ) : ℂ)) := by
      dsimp [b, k, Lfun]
      push_cast
      linear_combination (2 * (π : ℂ) * (c : ℂ) * (x : ℂ) / 3) * I_mul_I
    have hh : hankel0 ((k : ℂ) * b) * b = (pref : ℂ) * b ^ (1 / 2 : ℂ) * e0 *
        Complex.exp ((c : ℂ) * (I * ((4 * π / 3 * x * v : ℝ) : ℂ))) *
        (1 + hankelEps ((k : ℂ) * b)) := by
      rw [hankel0_eq_leading_mul hkb, hankelLeading, harg, Complex.exp_add]
      calc
        _ = ((2 / ((π : ℂ) * ((k : ℂ) * b))) ^ (1 / 2 : ℂ) * b) * e0 *
            Complex.exp ((c : ℂ) * (I * ((4 * π / 3 * x * v : ℝ) : ℂ))) *
            (1 + hankelEps ((k : ℂ) * b)) := by dsimp only [e0]; ring
        _ = _ := by rw [hpf]
    rw [mul_assoc, hh, h0Vir, hB b (upper_band_edge v)]
    dsimp only [S, phase]
    have he : b = (v : ℂ) + b₀ := rfl
    rw [← he]
    have hexp :
        Complex.exp ((c : ℂ) * Phi0 b + DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b + F b) =
        Complex.exp ((c : ℂ) * Phi0 b) *
          Complex.exp (DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b + F b) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hexp]
    simp only [mul_add, Complex.exp_add, δ]
    ring
  have hH := edge_hankel_representation ha hSD hc hx
  rw [← hhat] at hH
  change (hhatProf P c d x : ℂ) = (2 * π * c / 3 : ℂ) *
    ∫ v : ℝ, h0Vir P c d ((v : ℂ) + b₀) * hankel0 ((k : ℂ) * ((v : ℂ) + b₀)) * ((v : ℂ) + b₀) at hH
  simp_rw [hintegrand, integral_const_mul] at hH
  have hphase (v : ℝ) : starRingEnd ℂ (phase v) = I * ((c * phiDual v x : ℝ) : ℂ) := by
    dsimp [phase]
    rw [map_mul, conj_ofReal, upperCfu_conj_phase]
    push_cast
    ring
  have hconj := congrArg (starRingEnd ℂ) hH
  simp only [map_mul, conj_ofReal, map_div₀, map_neg, map_ofNat,
    ← integral_conj, ← exp_conj] at hconj
  simp only [hphase] at hconj
  have hreal : (2 * π * c / 3 : ℂ) * (pref : ℂ) = (Real.sqrt (2 * c / (3 * x)) : ℝ) := by
    exact_mod_cast hpref
  have he0 : starRingEnd ℂ e0 = Complex.exp (-(c * Lfun x : ℝ)) * Complex.exp ((π : ℂ) * I / 4) := by
    dsimp [e0]
    rw [← exp_conj, map_sub, map_neg, conj_ofReal, map_div₀, map_mul, conj_ofReal, conj_I, map_ofNat,
      mul_neg, neg_div, sub_neg_eq_add, Complex.exp_add]
  rw [he0] at hconj
  change ((-hhatProf P c d x * Real.exp (c * Lfun x) : ℝ) : ℂ) =
    (Real.sqrt (2 * c / (3 * x)) : ℝ) * Complex.exp ((π : ℂ) * I / 4) *
      ∫ v : ℝ, starRingEnd ℂ (S v) * Complex.exp (I * ((c * phiDual v x : ℝ) : ℂ))
  rw [ofReal_mul, ofReal_neg, ofReal_exp, hconj]
  have hC : Complex.exp (-(c * Lfun x : ℝ)) * Complex.exp (c * Lfun x : ℝ) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  let J := ∫ v : ℝ, starRingEnd ℂ (S v) * Complex.exp (I * ((c * phiDual v x : ℝ) : ℂ))
  calc
    _ = ((2 * π * c / 3 : ℂ) * (pref : ℂ)) * Complex.exp ((π : ℂ) * I / 4) * J *
        (Complex.exp (-(c * Lfun x : ℝ)) * Complex.exp (c * Lfun x : ℝ)) := by
      dsimp only [J]
      ring
    _ = _ := by rw [hreal, hC, mul_one]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.upperCfu_conj_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_conj_phase

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.upperCfu_comb_of_e2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_comb_of_e2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.upperCfu_hankel_of_edgeHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_hankel_of_edgeHyp

end FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
