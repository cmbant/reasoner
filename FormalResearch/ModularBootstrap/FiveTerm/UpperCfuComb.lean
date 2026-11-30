module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates
public import FormalResearch.ModularBootstrap.Upper.Saddle.EdgePhaseZero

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

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.upperCfu_conj_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_conj_phase

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.upperCfu_comb_of_e2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_comb_of_e2

end FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
