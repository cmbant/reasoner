module

public import FormalResearch.ModularBootstrap.GeneralWeight.GwKedgeSaddle
public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedDualR2Mass

/-!
# General-Weight Auxiliary Half-Cubic Data, Saddle Join, and Signed CFU Pairing (`cts:Kedge-signed`)

Source: `CFT/modular_bootstrap/paper/constant_term_universality.tex` (`ctu:five` lower half,
Step 0 and Lower transfer table row 4), `constant_term_slit_strip.tex` (`cts:Kedge-signed`).

Generalises the Virasoro signed CFU machinery (`LowerKedgeHalfCubicData`, `LowerKedgeSaddle`,
`LowerKedgeSigned`) to arbitrary `prob : FixedWeightProblem`:
* `gwBaux`, `gwHalfCubicAux`, `gwHalfCubicAux_B_eq`: auxiliary `HalfCubicData` with factor
  `(1 - 2 i V(s; a))⁻¹` sharing `r_a`, `s₁`, `ψ`, `uReal`, and `rAShrunk` with `gwHalfCubic`;
* `gw_kedge1_saddle`: `O(c'^{-3/2})` saddle deformation and tail join for `gwKedge1Eps`;
* `gwHalfCubic_uReal_lowerPhiInv`: exact match `(gwHalfCubic prob prob.hw).uReal c (lowerPhiInv phi c x).re = x`
  and polydisc containment for `phi = gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob)`;
* `gw_kedge_signed`: unconditional signed CFU pairing estimates on `[-R, R]` for both
  `gwKedgeEps prob.w (nullAmp prob) c (c^{-2}) (xR u) - fsK u` and
  `c⁻¹ * gwKedge1Eps prob.w (nullAmp prob) c (c^{-2}) (xR u)`.
-/

@[expose] public section

open Complex MeasureTheory Metric Set Filter Topology intervalIntegral
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Saddle
open FormalResearch.ModularBootstrap.GeneralWeight
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.SignUncertainty
open FormalResearch.SignUncertainty.CtSd
open FormalResearch.SignUncertainty.CtOsc
open FormalResearch.SignUncertainty.FineOrderSigned
open FormalResearch.SignUncertainty.FineOrderSigned.HalfCubicInternal

noncomputable section

/-! ### 1. Auxiliary general-weight `HalfCubicData` with `(1 - 2 i V(s; a))⁻¹` -/

/-- Auxiliary complex CFU amplitude `gwB prob hw n s a * (1 - 2 i virV s a)⁻¹`
for the `O(c⁻¹)` boundary correction `gwKedge1Eps`. -/
def gwBaux (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) (n : ℝ) (s a : ℂ) : ℂ :=
  gwB prob hw n s a * ((1 : ℂ) - 2 * Complex.I * virV s a)⁻¹

lemma gwBaux_symm (prob : FixedWeightProblem) (hw : 1 ≤ prob.w)
    (n : ℝ) (hn : 1 ≤ n) (x a : ℝ)
    (hx : |x| < (gwPoly prob hw).r_s) (ha : |a| < (gwPoly prob hw).r_a) :
    gwBaux prob hw n (-(x : ℂ)) (a : ℂ) = starRingEnd ℂ (gwBaux prob hw n (x : ℂ) (a : ℂ)) := by
  let gp := gwPoly prob hw
  have hVim : (virV (x : ℂ) (a : ℂ)).im = 0 :=
    (virPoly.hsym x a (hx.trans_le gp.hrs_le_vir) (ha.trans_le gp.hra_le_vir)).1
  have hVneg : virV (-(x : ℂ)) (a : ℂ) = -virV (x : ℂ) (a : ℂ) := virV_neg _ _
  have hW_sym : ((1 : ℂ) - 2 * Complex.I * virV (-(x : ℂ)) (a : ℂ))⁻¹ =
      starRingEnd ℂ (((1 : ℂ) - 2 * Complex.I * virV (x : ℂ) (a : ℂ))⁻¹) := by
    rw [hVneg, map_inv₀, map_sub, map_one, map_mul, map_mul, map_ofNat, Complex.conj_I,
      Complex.conj_eq_iff_im.mpr hVim]
    ring_nf
  have hB_sym : gwB prob hw n (-(x : ℂ)) (a : ℂ) =
      starRingEnd ℂ (gwB prob hw n (x : ℂ) (a : ℂ)) := gp.hsym n x a hn hx ha
  unfold gwBaux
  rw [hB_sym, hW_sym, ← map_mul]

/-- Existence of the auxiliary general-weight `HalfCubicData` for `gwBaux`, sharing `r_a`, `s₁`,
and `ψ = gwPsi prob hw` with `gwHalfCubic prob hw`. -/
theorem gwHalfCubicAux_exists (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    ∃ d_aux : HalfCubicData,
      d_aux.r_a = (gwHalfCubic prob hw).r_a ∧
      d_aux.s₁ = (gwHalfCubic prob hw).s₁ ∧
      d_aux.ψ = (gwHalfCubic prob hw).ψ ∧
      (∀ {n : ℝ}, 1 ≤ n → ∀ {a s : ℂ}, a ∈ ball (0 : ℂ) d_aux.r_a → ‖s‖ < gwR0 prob hw →
        d_aux.B n a s = gwBaux prob hw n s a) := by
  let gp := gwPoly prob hw
  let r₀ : ℝ := gp.r_s / 2
  let r_q : ℝ := r₀ ^ 2 / 2
  let r_a' : ℝ := min gp.r_a (r₀ ^ 2 / 4)
  let s₁ : ℝ := r₀ / 2
  let M_Baux : ℝ := gp.M_G0 * (1 + virPoly.K_b) * 2
  have hr₀ : 0 < r₀ := half_pos gp.hrs
  have hr₀s : r₀ < gp.r_s := half_lt_self gp.hrs
  have hBq : ∀ n, 1 ≤ n → ∀ a ∈ ball (0 : ℂ) r_a',
      DifferentiableOn ℂ (fun ζ => gwBaux prob hw n ζ a) (ball 0 gp.r_s) := fun n hn a ha => by
    have ha_gp : a ∈ ball (0 : ℂ) gp.r_a := ball_subset_ball (min_le_left _ _) ha
    have ha_vir : a ∈ ball (0 : ℂ) virPoly.r_a := ball_subset_ball gp.hra_le_vir ha_gp
    exact ((gp.hG_s a ha_gp).mul
      ((virPoly.hEb_s n hn a ha_vir).mono (ball_subset_ball gp.hrs_le_vir))).mul
      ((virPoly.hW_s a ha_vir).mono (ball_subset_ball gp.hrs_le_vir))
  have hBa : ∀ n, 1 ≤ n → ∀ ζ ∈ ball (0 : ℂ) gp.r_s,
      DifferentiableOn ℂ (fun a => gwBaux prob hw n ζ a) (ball 0 r_a') := fun n hn ζ hζ => by
    have hζ_vir : ζ ∈ ball (0 : ℂ) virPoly.r_s := ball_subset_ball gp.hrs_le_vir hζ
    have hsub_a : ball (0 : ℂ) r_a' ⊆ ball (0 : ℂ) virPoly.r_a :=
      ball_subset_ball ((min_le_left _ _).trans gp.hra_le_vir)
    exact (((gp.hG_a ζ hζ).mono (ball_subset_ball (min_le_left _ _))).mul
      ((virPoly.hEb_a n hn ζ hζ_vir).mono hsub_a)).mul
      ((virPoly.hW_a ζ hζ_vir).mono hsub_a)
  have hB_bd : ∀ n, 1 ≤ n → ∀ ζ ∈ sphere (0 : ℂ) r₀, ∀ a ∈ ball (0 : ℂ) r_a',
      ‖gwBaux prob hw n ζ a‖ ≤ M_Baux := fun n hn ζ hζ a ha => by
    have hζs : ζ ∈ ball (0 : ℂ) gp.r_s := by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hζ]; exact hr₀s
    have hζ_vir : ζ ∈ ball (0 : ℂ) virPoly.r_s := ball_subset_ball gp.hrs_le_vir hζs
    have ha_gp : a ∈ ball (0 : ℂ) gp.r_a := ball_subset_ball (min_le_left _ _) ha
    have ha_vir : a ∈ ball (0 : ℂ) virPoly.r_a := ball_subset_ball gp.hra_le_vir ha_gp
    have h1 := gp.hG_bd ζ hζs a ha_gp
    have h2 : ‖virEb n ζ a‖ ≤ 1 + virPoly.K_b := by
      have hsub := virPoly.hEb_bd n ζ a hn hζ_vir ha_vir
      have hn1 : n⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
      calc ‖virEb n ζ a‖ = ‖(virEb n ζ a - 1) + 1‖ := by ring_nf
        _ ≤ ‖virEb n ζ a - 1‖ + 1 := by simpa only [norm_one] using norm_add_le (virEb n ζ a - 1) 1
        _ ≤ virPoly.K_b * n⁻¹ + 1 := by linarith
        _ ≤ virPoly.K_b * 1 + 1 := by have := virPoly.hKb; gcongr
        _ = 1 + virPoly.K_b := by ring
    have h3 : ‖((1 : ℂ) - 2 * Complex.I * virV ζ a)⁻¹‖ ≤ 2 := virPoly.hW_bd ζ hζ_vir a ha_vir
    unfold gwBaux gwB
    rw [norm_mul, norm_mul]
    have h12 : ‖gwPhaseFactor prob hw ζ a‖ * ‖virEb n ζ a‖ ≤ gp.M_G0 * (1 + virPoly.K_b) :=
      mul_le_mul h1 h2 (norm_nonneg _) gp.hMG0
    exact mul_le_mul h12 h3 (norm_nonneg _) (mul_nonneg gp.hMG0 (by have := virPoly.hKb; positivity))
  let d_aux : HalfCubicData :=
    { r_q := r_q
      r_a := r_a'
      s₁ := s₁
      M_E := 2 * M_Baux
      M_O := (2 / r₀) * M_Baux
      M_ψ := gp.M_ψ'
      hr_q := by positivity
      hr_a := lt_min gp.hra (by positivity)
      hs₁ := half_pos hr₀
      hs₁_sq := by dsimp [s₁, r_q]; nlinarith
      hM_E := by have := gp.hMG0; have := virPoly.hKb; positivity
      hM_O := by have := gp.hMG0; have := virPoly.hKb; positivity
      hM_ψ := gp.hMψ'
      E := fun n q a => evenCauchy (gwBaux prob hw n) r₀ q a
      O := fun n q a => oddCauchy (gwBaux prob hw n) r₀ q a
      ψ := gwPsi prob hw
      hE_q := fun n a hn ha => differentiableOn_evenCauchy_q hr₀ hr₀s (hBq n hn) (hB_bd n hn) ha
      hE_a := fun n q hn hq => differentiableOn_evenCauchy_a hr₀ hr₀s (hBq n hn) (hBa n hn) (hB_bd n hn) hq
      hE_bd := fun n q a hn hq ha => evenCauchy_norm_le' hr₀ hq fun ζ hζ => hB_bd n hn ζ hζ a ha
      hE_real := fun n q a hn hq ha => evenCauchy_real_of_symm hr₀ hr₀s (hBq n hn) (hB_bd n hn)
        (fun x a' hx ha' => gwBaux_symm prob hw n hn x a' hx (lt_of_lt_of_le ha' (min_le_left _ _))) hq ha
      hO_q := fun n a hn ha => differentiableOn_oddCauchy_q hr₀ hr₀s (hBq n hn) (hB_bd n hn) ha
      hO_a := fun n q hn hq => differentiableOn_oddCauchy_a hr₀ hr₀s (hBq n hn) (hBa n hn) (hB_bd n hn) hq
      hO_bd := fun n q a hn hq ha => oddCauchy_norm_le hr₀ hq fun ζ hζ => hB_bd n hn ζ hζ a ha
      hO_real := fun n q a hn hq ha => oddCauchy_real_of_symm hr₀ hr₀s (hBq n hn) (hB_bd n hn)
        (fun x a' hx ha' => gwBaux_symm prob hw n hn x a' hx (lt_of_lt_of_le ha' (min_le_left _ _))) hq ha
      hψ_a := fun n hn => (gp.hPsi_a n hn).mono (ball_subset_ball (min_le_left _ _))
      hψ_bd := fun n a hn ha => gp.hPsi_bd n a hn (ball_subset_ball (min_le_left _ _) ha)
      hψ_real := fun n a hn ha => gp.hPsi_real n a hn (lt_of_lt_of_le ha (min_le_left _ _)) }
  exact ⟨d_aux, rfl, rfl, rfl, fun {n} hn {a s} ha hs =>
    evenCauchy_add_oddCauchy hr₀ hr₀s (hBq n hn a ha) hs⟩

/-- Canonical auxiliary general-weight `HalfCubicData` for `gwBaux`. -/
def gwHalfCubicAux (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) : HalfCubicData :=
  Classical.choose (gwHalfCubicAux_exists prob hw)

lemma gwHalfCubicAux_spec (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    (gwHalfCubicAux prob hw).r_a = (gwHalfCubic prob hw).r_a ∧
    (gwHalfCubicAux prob hw).s₁ = (gwHalfCubic prob hw).s₁ ∧
    (gwHalfCubicAux prob hw).ψ = (gwHalfCubic prob hw).ψ ∧
    (∀ {n : ℝ}, 1 ≤ n → ∀ {a s : ℂ}, a ∈ ball (0 : ℂ) (gwHalfCubicAux prob hw).r_a →
      ‖s‖ < gwR0 prob hw → (gwHalfCubicAux prob hw).B n a s = gwBaux prob hw n s a) :=
  Classical.choose_spec (gwHalfCubicAux_exists prob hw)

lemma gwHalfCubicAux_r_a_eq (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    (gwHalfCubicAux prob hw).r_a = (gwHalfCubic prob hw).r_a :=
  (gwHalfCubicAux_spec prob hw).1

lemma gwHalfCubicAux_s₁_eq (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    (gwHalfCubicAux prob hw).s₁ = (gwHalfCubic prob hw).s₁ :=
  (gwHalfCubicAux_spec prob hw).2.1

lemma gwHalfCubicAux_ψ_eq (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    (gwHalfCubicAux prob hw).ψ = (gwHalfCubic prob hw).ψ :=
  (gwHalfCubicAux_spec prob hw).2.2.1

lemma gwHalfCubicAux_uReal_eq (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    (gwHalfCubicAux prob hw).uReal = (gwHalfCubic prob hw).uReal := by
  funext n a
  unfold HalfCubicData.uReal HalfCubicData.aHat
  rw [gwHalfCubicAux_ψ_eq]

lemma gwHalfCubicAux_rAShrunk_eq (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    (gwHalfCubicAux prob hw).rAShrunk = (gwHalfCubic prob hw).rAShrunk := by
  unfold HalfCubicData.rAShrunk
  rw [gwHalfCubicAux_r_a_eq, gwHalfCubicAux_s₁_eq]

lemma gwHalfCubicAux_B_eq (prob : FixedWeightProblem) (hw : 1 ≤ prob.w)
    {n : ℝ} (hn : 1 ≤ n) {a s : ℂ} (ha : a ∈ ball (0 : ℂ) (gwHalfCubicAux prob hw).r_a)
    (hs : ‖s‖ < gwR0 prob hw) :
    (gwHalfCubicAux prob hw).B n a s = gwBaux prob hw n s a :=
  (gwHalfCubicAux_spec prob hw).2.2.2 hn ha hs

/-! ### 2. General-weight saddle equivalence `gw_kedge1_saddle` for `gwKedge1Eps` -/

private lemma gwKedgeAmp0Aux_oscAmpBound (prob : FixedWeightProblem) {v₀ : ℝ} (hv₀ : 0 < v₀) :
    ∃ K0 K1 K2 L1 L2 : ℝ, 0 ≤ K0 ∧ 0 ≤ K1 ∧ 0 ≤ K2 ∧ 0 ≤ L1 ∧ 0 ≤ L2 ∧
      ∀ {ε : ℝ}, ε ∈ Ioo (0 : ℝ) (1 / 2) →
        ∃ F1 F2 : ℝ → ℂ, ∃ h : OscAmpBound v₀ (gwKedgeAmp0Aux prob ε) F1 F2,
          h.K0 ≤ K0 ∧ h.K1 ≤ K1 ∧ h.K2 ≤ K2 ∧ h.L1 ≤ L1 ∧ h.L2 ≤ L2 := by
  obtain ⟨CK0, CK1, CK2, CL1, CL2, hCK0, hCK1, hCK2, hCL1, hCL2, hOsc0⟩ :=
    gwKedgeAmp0_oscAmpBound prob hv₀
  obtain ⟨_, _, ⟨hR⟩⟩ := auxInv_oscAmpBound hv₀
  let K0 : ℝ := CK0 * hR.K0
  let K1 : ℝ := CK1 * hR.K0 + CK0 * hR.K1
  let K2 : ℝ := CK2 * hR.K0 + 2 * (CK1 * hR.K1) + CK0 * hR.K2
  let L1 : ℝ := hR.K0 * CL1 + CK0 * hR.L1
  let L2 : ℝ := hR.K0 * CL2 + 2 * (CK1 * hR.L1) + CK0 * hR.L2
  refine ⟨K0, K1, K2, L1, L2,
    mul_nonneg hCK0 hR.hK0,
    add_nonneg (mul_nonneg hCK1 hR.hK0) (mul_nonneg hCK0 hR.hK1),
    add_nonneg (add_nonneg (mul_nonneg hCK2 hR.hK0) (by nlinarith [hCK1, hR.hK1])) (mul_nonneg hCK0 hR.hK2),
    add_nonneg (mul_nonneg hR.hK0 hCL1) (mul_nonneg hCK0 hR.hL1),
    add_nonneg (add_nonneg (mul_nonneg hR.hK0 hCL2) (by nlinarith [hCK1, hR.hL1])) (mul_nonneg hCK0 hR.hL2),
    fun {ε} hε => ?_⟩
  obtain ⟨_, _, hk, hk0, hk1, hk2, hkl1, hkl2⟩ := hOsc0 hε
  let haux := hk.mul hR
  have := hR.hK0; have := hR.hK1; have := hR.hK2; have := hR.hL1; have := hR.hL2
  refine ⟨_, _, haux, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp [haux, OscAmpBound.mul, K0, K1, K2, L1, L2] <;> gcongr

private lemma gwKedgeAmp0Aux_differentiableAt (prob : FixedWeightProblem) {ε v : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) (hv : 0 < v) :
    DifferentiableAt ℝ (gwKedgeAmp0Aux prob ε) v := by
  have h1 := gwKedgeAmp0_differentiableAt prob hε hv
  have hne : (1 : ℂ) - 2 * Complex.I * (v : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h2 : DifferentiableAt ℝ (fun t : ℝ => ((1 : ℂ) - 2 * Complex.I * (t : ℂ))⁻¹) v :=
    ((differentiableAt_const _).sub
      ((differentiableAt_const _).mul Complex.ofRealCLM.differentiableAt)).inv hne
  exact h1.mul h2

private lemma halfCubic_B_cont_and_bd (d : HalfCubicData) {c' a lam : ℝ}
    (hc1 : 1 ≤ c') (hlam_pos : 0 < lam) (ha_hc_mem : (a : ℂ) ∈ ball (0 : ℂ) d.r_a) :
    ContinuousOn (fun w : ℂ => d.B c' a ((lam : ℂ) * w)) (ball 0 (Rs d / lam)) ∧
    ∀ w ∈ ball (0 : ℂ) (Rs d / lam), ‖d.B c' a ((lam : ℂ) * w)‖ ≤ d.M_E + Rs d * d.M_O := by
  have hlt_w : ∀ w ∈ ball (0 : ℂ) (Rs d / lam), ‖(lam : ℂ) * w‖ < Rs d := fun w hw => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos]
    have hwlt : ‖w‖ < Rs d / lam := mem_ball_zero_iff.mp hw
    have := mul_lt_mul_of_pos_left hwlt hlam_pos
    rwa [mul_div_cancel₀ _ hlam_pos.ne'] at this
  have hq_mem : ∀ w ∈ ball (0 : ℂ) (Rs d / lam), ((lam : ℂ) * w) ^ 2 ∈ ball (0 : ℂ) d.r_q := fun w hw => by
    have hlt := hlt_w w hw
    have hwn : ‖(lam : ℂ) * w‖ ^ 2 < d.r_q :=
      (pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)).trans
        (by rw [(radii_chain d).2.2.2.2.2.2.2.2.2.2]; have rc := radii_chain d
            linarith only [rc.2.2.2.2.1, rc.2.2.2.2.2.1, rc.2.2.2.2.2.2.1,
              rc.2.2.2.2.2.2.2.1, rc.2.2.2.2.2.2.2.2.1])
    simpa [mem_ball_zero_iff, norm_pow] using hwn
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · have hqm := hq_mem w hw
    have hdE := ((d.hE_q c' (a : ℂ) hc1 ha_hc_mem _ hqm).differentiableAt
      (isOpen_ball.mem_nhds hqm)).continuousAt
    have hdO := ((d.hO_q c' (a : ℂ) hc1 ha_hc_mem _ hqm).differentiableAt
      (isOpen_ball.mem_nhds hqm)).continuousAt
    have hsq : ContinuousAt (fun z : ℂ => ((lam : ℂ) * z) ^ 2) w := by fun_prop
    exact ((hdE.comp_of_eq hsq rfl).add
      ((by fun_prop : ContinuousAt (fun z : ℂ => Complex.I * ((lam : ℂ) * z)) w).mul
        (hdO.comp_of_eq hsq rfl))).continuousWithinAt
  · have hlt := hlt_w w hw
    have hqm := hq_mem w hw
    have hE := d.hE_bd c' (((lam : ℂ) * w) ^ 2) (a : ℂ) hc1 hqm ha_hc_mem
    have hO := d.hO_bd c' (((lam : ℂ) * w) ^ 2) (a : ℂ) hc1 hqm ha_hc_mem
    unfold HalfCubicData.B
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    have : ‖(lam : ℂ) * w‖ * ‖d.O c' (((lam : ℂ) * w) ^ 2) (a : ℂ)‖ ≤ Rs d * d.M_O :=
      mul_le_mul hlt.le hO (norm_nonneg _) (Real.sqrt_nonneg _)
    linarith only [hE, this]

private lemma gw_kedge1_hBT (prob : FixedWeightProblem) (hw : 1 ≤ prob.w)
    {c' a s : ℝ} (hc2 : 2 ≤ c') (hs_pos : 0 < s)
    (hx'_lo : xiStar / 2 ≤ (virXPrime (a : ℂ)).re) (hx'_im : (virXPrime (a : ℂ)).im = 0)
    (hV_im : (virV (s : ℂ) (a : ℂ)).im = 0) (hTs_pos : 0 < (virV (s : ℂ) (a : ℂ)).re)
    (hth_eq : gwThetaOutC prob hw ((virV (s : ℂ) (a : ℂ)).re : ℂ) =
      (Complex.arg (GoutWA prob.w (nullAmp prob)
        (Complex.I * (lowerY (edgeF (virV (s : ℂ) (a : ℂ)).re) : ℂ))) : ℂ))
    (hmgeo_eq : virMGeo (s : ℂ) (a : ℂ) =
      (((√(2 * π / 3) * √(edgeF' (virV (s : ℂ) (a : ℂ)).re / s) *
          (deriv (fun σ => virV σ (a : ℂ)) (s : ℂ)).re *
          ((1 - Real.exp (-4 * π * edgeF (virV (s : ℂ) (a : ℂ)).re)) /
            (1 - Real.exp (-4 * π * (virXPrime (a : ℂ)).re))) ^ 2 : ℝ) : ℂ))) :
    let x' := (virXPrime (a : ℂ)).re
    let Ts := (virV (s : ℂ) (a : ℂ)).re
    let T1s := (deriv (fun σ => virV σ (a : ℂ)) (s : ℂ)).re
    let C_scale : ℂ := Complex.exp (Complex.I * (π : ℂ) / 4) *
      (((√(2 * c' / 3) * (nullAmp prob x')⁻¹ : ℝ)) : ℂ)
    (C_scale * gwKedgeAmp0Aux prob (c' ^ (-2 : ℝ)) Ts) * ((T1s : ℝ) : ℂ) =
    (((√(c' / π) : ℝ) : ℂ) * Complex.exp (Complex.I * (π / 4 : ℝ))) * csr (s : ℂ) *
      (gwBaux prob hw c' (s : ℂ) (a : ℂ) *
        Complex.exp (Complex.I * (s : ℂ) * (gwHalfCubicAux prob hw).ψ c' (a : ℂ))) := by
  intro x' Ts T1s C_scale
  have hcpos : 0 < c' := by linarith
  have hV_c : virV (s : ℂ) (a : ℂ) = (Ts : ℂ) := Complex.ext rfl hV_im
  have hX_c : virXPrime (a : ℂ) = (x' : ℂ) := Complex.ext rfl hx'_im
  have hy_c : yVirC (virV (s : ℂ) (a : ℂ)) = (lowerY (edgeF Ts) : ℂ) := by
    rw [hV_c]; exact yVirC_ofReal_nonneg hTs_pos.le
  have hExp_cancel : Complex.exp (Complex.I * (gwThetaOutC prob hw (virV (s : ℂ) (a : ℂ)) - (s : ℂ) * gwPsi prob hw 0 (a : ℂ))) *
      Complex.exp (-Complex.I * (s : ℂ) * (virPsi c' (a : ℂ) - virPsi 0 (a : ℂ))) *
      Complex.exp (Complex.I * (s : ℂ) * (gwHalfCubicAux prob hw).ψ c' (a : ℂ)) =
      Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
        (Complex.I * (lowerY (edgeF Ts) : ℂ))) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, hV_c, hth_eq,
      show (gwHalfCubicAux prob hw).ψ = gwPsi prob hw from gwHalfCubicAux_ψ_eq prob hw]
    have hsub := gwPsi_sub_zero prob hw hc2 (a : ℂ)
    congr 1; linear_combination Complex.I * (s : ℂ) * hsub
  have hcsr_s : csr (s : ℂ) = (√s : ℂ) := by
    unfold csr
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hs_pos.le, Real.sqrt_eq_rpow]
  have hsqrt_F' : √s * √(edgeF' Ts / s) = √(edgeF' Ts) := by
    rw [Real.sqrt_div (edgeF'_pos hTs_pos).le, mul_comm, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hs_pos).ne']
  have hsqrt_c : √(c' / π) * √(2 * π / 3) = √(2 * c' / 3) := by
    rw [← Real.sqrt_mul (div_nonneg hcpos.le Real.pi_pos.le)]
    congr 1; field_simp [Real.pi_pos.ne']
  have hAmp_eq : gwAmpRatio prob (s : ℂ) (a : ℂ) =
      ((nullAmp prob (edgeF Ts) / nullAmp prob x' *
        ((1 - Real.exp (-4 * π * x')) / (1 - Real.exp (-4 * π * edgeF Ts))) ^ 2 : ℝ) : ℂ) := by
    unfold gwAmpRatio
    rw [hV_c, virEdgeFC_ofReal, hX_c, nullPolyExpC_ofReal, nullPolyExpC_ofReal]
    have h1 : (-4 * (π : ℂ) * (x' : ℂ)) = ((-4 * π * x' : ℝ) : ℂ) := by push_cast; ring
    have h2 : (-4 * (π : ℂ) * (edgeF Ts : ℂ)) = ((-4 * π * edgeF Ts : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
    unfold nullAmp; push_cast; ring
  have h1e_pos : 0 < 1 - Real.exp (-4 * π * edgeF Ts) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    have hge : xiStar ≤ edgeF Ts := by
      rw [← edgeF_zero]; exact edgeF_strictMonoOn.monotoneOn le_rfl hTs_pos.le hTs_pos.le
    nlinarith only [Real.pi_pos, xiStar_pos, hge]
  have h1x_pos : 0 < 1 - Real.exp (-4 * π * x') := by
    rw [sub_pos, Real.exp_lt_one_iff]; nlinarith only [Real.pi_pos, xiStar_pos, hx'_lo]
  have hmgeo_amp : virMGeo (s : ℂ) (a : ℂ) * gwAmpRatio prob (s : ℂ) (a : ℂ) =
      ((√(2 * π / 3) * √(edgeF' Ts / s) * T1s * (nullAmp prob (edgeF Ts) / nullAmp prob x') : ℝ) : ℂ) := by
    rw [hmgeo_eq, hAmp_eq, ← Complex.ofReal_mul]; congr 1
    set A : ℝ := 1 - Real.exp (-4 * π * edgeF Ts)
    set B : ℝ := 1 - Real.exp (-4 * π * x')
    have hAB : (A / B) ^ 2 * (B / A) ^ 2 = 1 := by
      rw [← mul_pow, div_mul_div_cancel₀ h1x_pos.ne', div_self h1e_pos.ne', one_pow]
    change (√(2 * π / 3) * √(edgeF' Ts / s) * T1s * (A / B) ^ 2) *
        (nullAmp prob (edgeF Ts) / nullAmp prob x' * (B / A) ^ 2) = _
    calc (√(2 * π / 3) * √(edgeF' Ts / s) * T1s * (A / B) ^ 2) *
          (nullAmp prob (edgeF Ts) / nullAmp prob x' * (B / A) ^ 2)
        = (√(2 * π / 3) * √(edgeF' Ts / s) * T1s * (nullAmp prob (edgeF Ts) / nullAmp prob x')) *
            ((A / B) ^ 2 * (B / A) ^ 2) := by ring
      _ = _ := by rw [hAB, mul_one]
  have hgs_eq_s : gwBaux prob hw c' (s : ℂ) (a : ℂ) *
        Complex.exp (Complex.I * (s : ℂ) * (gwHalfCubicAux prob hw).ψ c' (a : ℂ)) =
      (virMGeo (s : ℂ) (a : ℂ) * gwAmpRatio prob (s : ℂ) (a : ℂ)) *
      lowerMt (c' ^ (-2 : ℝ)) (Complex.I * (lowerY (edgeF Ts) : ℂ)) ^ 2 *
      Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
        (Complex.I * (lowerY (edgeF Ts) : ℂ))) : ℂ)) *
      ((1 : ℂ) - 2 * Complex.I * (Ts : ℂ))⁻¹ := by
    unfold gwBaux gwB gwPhaseFactor virEb
    simp only [hc2, ↓reduceIte]; rw [hy_c, hV_c]
    calc (virMGeo (s : ℂ) (a : ℂ) * gwAmpRatio prob (s : ℂ) (a : ℂ) *
            Complex.exp (Complex.I * (gwThetaOutC prob hw (Ts : ℂ) - (s : ℂ) * gwPsi prob hw 0 (a : ℂ))) *
          (lowerMt (c' ^ (-2 : ℝ)) (Complex.I * (lowerY (edgeF Ts) : ℂ)) ^ 2 *
            Complex.exp (-Complex.I * (s : ℂ) * (virPsi c' (a : ℂ) - virPsi 0 (a : ℂ))))) *
          ((1 : ℂ) - 2 * Complex.I * (Ts : ℂ))⁻¹ *
          Complex.exp (Complex.I * (s : ℂ) * (gwHalfCubicAux prob hw).ψ c' (a : ℂ))
        = (virMGeo (s : ℂ) (a : ℂ) * gwAmpRatio prob (s : ℂ) (a : ℂ)) *
            lowerMt (c' ^ (-2 : ℝ)) (Complex.I * (lowerY (edgeF Ts) : ℂ)) ^ 2 *
            (Complex.exp (Complex.I * (gwThetaOutC prob hw (virV (s : ℂ) (a : ℂ)) - (s : ℂ) * gwPsi prob hw 0 (a : ℂ))) *
              Complex.exp (-Complex.I * (s : ℂ) * (virPsi c' (a : ℂ) - virPsi 0 (a : ℂ))) *
              Complex.exp (Complex.I * (s : ℂ) * (gwHalfCubicAux prob hw).ψ c' (a : ℂ))) *
            ((1 : ℂ) - 2 * Complex.I * (Ts : ℂ))⁻¹ := by rw [hV_c]; ring
      _ = _ := by rw [hExp_cancel]
  rw [hgs_eq_s, hmgeo_amp, hcsr_s]
  dsimp [C_scale]; unfold gwKedgeAmp0Aux gwKedgeAmp0
  have hpi4 : Complex.I * (π : ℂ) / 4 = Complex.I * ((π / 4 : ℝ) : ℂ) := by push_cast; ring
  have hreal_id : √(2 * c' / 3) * (nullAmp prob x')⁻¹ * (nullAmp prob (edgeF Ts) * √(edgeF' Ts)) * T1s =
      √(c' / π) * √s * (√(2 * π / 3) * √(edgeF' Ts / s) * T1s * (nullAmp prob (edgeF Ts) / nullAmp prob x')) := by
    rw [← hsqrt_c, ← hsqrt_F']; ring
  rw [hpi4]
  calc Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) * ((√(2 * c' / 3) * (nullAmp prob x')⁻¹ : ℝ) : ℂ) *
          (lowerMt (c' ^ (-2 : ℝ)) (Complex.I * (lowerY (edgeF Ts) : ℂ)) ^ 2 *
            Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
              (Complex.I * (lowerY (edgeF Ts) : ℂ))) : ℂ)) *
            ((nullAmp prob (edgeF Ts) * √(edgeF' Ts) : ℝ) : ℂ) *
            ((1 : ℂ) - 2 * Complex.I * (Ts : ℂ))⁻¹) * ((T1s : ℝ) : ℂ)
      = Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) *
          ((√(2 * c' / 3) * (nullAmp prob x')⁻¹ * (nullAmp prob (edgeF Ts) * √(edgeF' Ts)) * T1s : ℝ) : ℂ) *
          lowerMt (c' ^ (-2 : ℝ)) (Complex.I * (lowerY (edgeF Ts) : ℂ)) ^ 2 *
          Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
            (Complex.I * (lowerY (edgeF Ts) : ℂ))) : ℂ)) *
          ((1 : ℂ) - 2 * Complex.I * (Ts : ℂ))⁻¹ := by push_cast; ring
    _ = _ := by rw [hreal_id]; push_cast; ring

/-- **General-weight auxiliary saddle equivalence (`gw_kedge1_saddle`, `cts:Kedge-signed`)**:
`O(c' ^ (-3 / 2))` equivalence between `gwKedge1Eps prob.w (nullAmp prob) c' (c' ^ (-2)) (virXPrime a).re`
and `fsOpCh (fsChain hR1 hRR hUR) u (fun w => (gwHalfCubicAux prob hw).B c' a (lam * w))`
uniformly on `|a| < a_cut`. -/
theorem gw_kedge1_saddle (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    ∃ a_cut c₀ C_ext : ℝ, 0 < a_cut ∧ a_cut ≤ (gwHalfCubicAux prob hw).rAShrunk ∧ 2 ≤ c₀ ∧
      (gwHalfCubicAux prob hw).n₀ ≤ c₀ ∧ 0 ≤ C_ext ∧
      ∀ {c' a : ℝ}, c₀ ≤ c' → |a| < a_cut →
        let d := gwHalfCubicAux prob hw
        let lam := c' ^ (-(1 / 3 : ℝ))
        let R_c := d.s₁ / lam
        let R₀ := HalfCubicInternal.Rs d / lam
        let u := d.uReal c' a
        ∀ (hR1 : 1 ≤ R_c) (hRR : R_c < R₀) (hUR : CtSd.kap * |u| ≤ R_c ^ 2 / 16),
          |gwKedge1Eps prob.w (nullAmp prob) c' (c' ^ (-2 : ℝ)) (virXPrime (a : ℂ)).re -
            fsOpCh (fsChain hR1 hRR hUR) u (fun w => d.B c' a ((lam : ℂ) * w))| ≤
            C_ext * c' ^ (-(3 / 2 : ℝ)) := by
  let d := gwHalfCubicAux prob hw
  let gp := gwPoly prob hw
  obtain ⟨p⟩ := gwSaddleSetup prob hw
  obtain ⟨K0, K1, K2, L1, L2, hK0, hK1, hK2, hL1, hL2, hOsc_spec⟩ :=
    gwKedgeAmp0Aux_oscAmpBound prob p.hv_pos
  obtain ⟨hq0_pos, hq_bds⟩ := nullPoly_exp_bounds prob (x₀ := xiStar / 2) (by positivity [xiStar_pos])
  set q₀ : ℝ := prob.nullPoly (Real.exp (-4 * π * (xiStar / 2)))
  let c₀ : ℝ := max 2 (max d.n₀ (max (p.s_cut⁻¹ ^ 3) (32 * d.M_ψ / p.s_cut ^ 2 + 1)))
  have hc₀2 : 2 ≤ c₀ := le_max_left _ _
  have hc₀n : d.n₀ ≤ c₀ := (le_max_left d.n₀ _).trans (le_max_right (2 : ℝ) _)
  let Cb : ℝ := gp.M_G0 * (1 + virPoly.K_b) * 2 * Real.exp (3 * p.s_cut * d.M_ψ)
  have hCb : 0 ≤ Cb := by have := gp.hMG0; have := virPoly.hKb; positivity
  let scaleMax : ℝ := √(2 / 3) * q₀⁻¹
  let tailQ : ℝ := L2 / p.δ_lo ^ 2 + (3 / 2 : ℝ) * K1 / p.δ_lo ^ 2 +
    (1 / 2 : ℝ) * K0 * ((2 * π) / edgeF' p.v_lo) / p.δ_lo ^ 2 +
    (4 * π / 3) * K0 / p.δ_lo ^ 3
  have hF'v0 : 0 < edgeF' p.v_lo := edgeF'_pos p.hv_pos
  have htailQ_nn : 0 ≤ tailQ := by have := p.hδ_pos; dsimp [tailQ]; positivity
  let C_seg : ℝ := (1 / √π) * ((16 * (2 * Cb) / p.s_cut ^ (3 / 2 : ℝ) +
    1024 * (2 * Cb) / p.s_cut ^ (9 / 2 : ℝ)) * (32 / p.s_cut ^ (9 / 2 : ℝ)) +
    320000 * (2 * Cb) / p.s_cut ^ (9 / 2 : ℝ))
  let C_tail : ℝ := scaleMax * tailQ
  let M_B : ℝ := d.M_E + Rs d * d.M_O
  have hMB_nn : 0 ≤ M_B := add_nonneg d.hM_E (mul_nonneg (Real.sqrt_nonneg _) d.hM_O)
  let C_ray : ℝ := (128 / (3 * √π * p.s_cut ^ (9 / 2 : ℝ))) * M_B
  have ha_shrunk_d : p.a_cut ≤ d.rAShrunk := by
    rw [gwHalfCubicAux_rAShrunk_eq]; exact p.ha_shrunk
  refine ⟨p.a_cut, c₀, C_seg + C_tail + C_ray, p.ha_pos, ha_shrunk_d, hc₀2, hc₀n,
    by have := p.hs_pos; have := Real.sqrt_pos.mpr Real.pi_pos; dsimp [C_seg, C_tail, C_ray, scaleMax]; positivity, ?_⟩
  intro c' a hc' ha d' lam R_c R₀ u hRc1 hRcR hURc
  have hc2 : 2 ≤ c' := hc₀2.trans hc'
  have hc1 : 1 ≤ c' := by linarith
  have hcpos : 0 < c' := by linarith
  have hε_pos : 0 < c' ^ (-2 : ℝ) := Real.rpow_pos_of_pos hcpos _
  have hε_le : c' ^ (-2 : ℝ) ≤ 1 / 4 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hcpos.le, Real.rpow_natCast,
      one_div, inv_le_inv₀ (by positivity) (by norm_num)]
    nlinarith
  have hε_mem : c' ^ (-2 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hε_pos, by linarith⟩
  obtain ⟨hlam_pos, hlam_le1, hlam2, hlam3, _, _, _⟩ := rpow_lam_rels hc1
  have hlc : c' * lam ^ 3 = 1 := by dsimp [lam]; rw [hlam3, mul_inv_cancel₀ hcpos.ne']
  have hcs : p.s_cut⁻¹ ^ 3 ≤ c' :=
    ((le_max_left (p.s_cut⁻¹ ^ 3) _).trans ((le_max_right d.n₀ _).trans (le_max_right (2 : ℝ) _))).trans hc'
  have hRcut1 : 1 ≤ p.s_cut / lam := by
    rw [le_div_iff₀ hlam_pos, one_mul]
    have h1 : lam ^ 3 ≤ p.s_cut ^ 3 := by
      rw [hlam3]
      have hinv := (inv_le_inv₀ hcpos (pow_pos (inv_pos.mpr p.hs_pos) 3)).mpr hcs
      simpa [inv_pow] using hinv
    exact (pow_le_pow_iff_left₀ hlam_pos.le p.hs_pos.le (by norm_num : 3 ≠ 0)).mp h1
  let rr : ℝ := Real.sqrt (p.s_cut / lam)
  have hrr : 0 < rr := Real.sqrt_pos.mpr (by linarith)
  have hrr1 : 1 ≤ rr := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hRcut1
  have hrr2 : rr ^ 2 = p.s_cut / lam := Real.sq_sqrt (by positivity)
  have hsR : p.s_cut = lam * rr ^ 2 := by rw [hrr2, mul_div_cancel₀ _ hlam_pos.ne']
  have hRcut_lt : rr ^ 2 < 2 * rr ^ 2 := by linarith [pow_pos hrr 2]
  have hs_le_d : p.s_cut ≤ d.s₁ := by
    have h1 : p.s_cut ≤ d.s₁ / 2 := by rw [gwHalfCubicAux_s₁_eq]; exact p.hs_lt_s1
    linarith only [h1, d.hs₁]
  have hRcut_Rc : rr ^ 2 ≤ R_c := by rw [hrr2]; exact div_le_div_of_nonneg_right hs_le_d hlam_pos.le
  have hRcut_R₀ : rr ^ 2 < R₀ := hRcut_Rc.trans_lt hRcR
  have hRcut_pow9 : 1 / rr ^ 9 = p.s_cut ^ (-(9 / 2 : ℝ)) * c' ^ (-(3 / 2 : ℝ)) := by
    have hrc_eq : rr ^ 2 = p.s_cut * c' ^ (1 / 3 : ℝ) := by
      have hl : lam⁻¹ = c' ^ (1 / 3 : ℝ) := by
        have h1 : (c' ^ (1 / 3 : ℝ)) ^ 3 = c' := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hcpos.le]; norm_num
        have h2 : (lam⁻¹) ^ 3 = c' := by
          rw [inv_pow, inv_eq_iff_eq_inv]; exact eq_inv_of_mul_eq_one_right hlc
        exact (pow_left_inj₀ (inv_nonneg.2 hlam_pos.le) (by positivity) (by norm_num : 3 ≠ 0)).mp (h2.trans h1.symm)
      rw [hrr2, div_eq_mul_inv, hl]
    have hrr9 : rr ^ 9 = (rr ^ 2) ^ (9 / 2 : ℝ) := by
      rw [← Real.rpow_natCast rr 2, ← Real.rpow_mul hrr.le]; norm_num
    rw [hrr9, hrc_eq, Real.mul_rpow p.hs_pos.le (by positivity), ← Real.rpow_mul hcpos.le]
    rw [show (1 / 3 : ℝ) * (9 / 2 : ℝ) = 3 / 2 by norm_num]
    rw [one_div, mul_inv, ← Real.rpow_neg p.hs_pos.le, ← Real.rpow_neg hcpos.le]
  have hRcut_pow3 : 1 / rr ^ 3 ≤ p.s_cut ^ (-(3 / 2 : ℝ)) := by
    have hrr3 : rr ^ 3 = (rr ^ 2) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast rr 2, ← Real.rpow_mul hrr.le]; norm_num
    have h1 : p.s_cut ^ (3 / 2 : ℝ) ≤ (rr ^ 2) ^ (3 / 2 : ℝ) := by
      refine Real.rpow_le_rpow p.hs_pos.le ?_ (by norm_num)
      rw [hrr2, le_div_iff₀ hlam_pos]
      calc p.s_cut * lam ≤ p.s_cut * 1 := mul_le_mul_of_nonneg_left hlam_le1 p.hs_pos.le
        _ = p.s_cut := mul_one _
    rw [hrr3, one_div, Real.rpow_neg p.hs_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos p.hs_pos _) h1
  have hk0 : 0 < CtSd.kap := kap_pos
  let Ua : ℝ := a / (CtSd.kap * lam ^ 2)
  have hUa_eq : a = CtSd.kap * Ua * lam ^ 2 := by
    dsimp [Ua]
    have hden_ne : CtSd.kap * lam ^ 2 ≠ 0 := mul_ne_zero hk0.ne' (pow_ne_zero 2 hlam_pos.ne')
    calc a = (a / (CtSd.kap * lam ^ 2)) * (CtSd.kap * lam ^ 2) := (div_mul_cancel₀ a hden_ne).symm
      _ = CtSd.kap * (a / (CtSd.kap * lam ^ 2)) * lam ^ 2 := by ring
  have hMψ_cut : c'⁻¹ * d.M_ψ ≤ p.s_cut ^ 2 / 32 := by
    have hcψ : 32 * d.M_ψ / p.s_cut ^ 2 + 1 ≤ c' :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hc'
    have h1 : 32 * d.M_ψ / p.s_cut ^ 2 ≤ c' := by linarith only [hcψ]
    rw [div_le_iff₀ (sq_pos_of_pos p.hs_pos)] at h1
    rw [inv_mul_eq_div, div_le_div_iff₀ hcpos (by norm_num : (0 : ℝ) < 32)]
    nlinarith only [h1]
  have ha_hc_mem : (a : ℂ) ∈ ball (0 : ℂ) d.r_a := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact ha.trans_le (ha_shrunk_d.trans d.rAShrunk_lt.le)
  have ha_gp_mem : (a : ℂ) ∈ ball (0 : ℂ) gp.r_a := by
    rw [gwHalfCubicAux_r_a_eq] at ha_hc_mem
    exact ball_subset_ball (min_le_left _ _) ha_hc_mem
  have ha_vir_mem : (a : ℂ) ∈ ball (0 : ℂ) virPoly.r_a := ball_subset_ball gp.hra_le_vir ha_gp_mem
  have hψ_im : (d.ψ c' (a : ℂ)).im = 0 :=
    d.hψ_real c' a hc1 (ha.trans_le (ha_shrunk_d.trans d.rAShrunk_lt.le))
  have hψ_nm : ‖d.ψ c' (a : ℂ)‖ ≤ d.M_ψ := d.hψ_bd c' (a : ℂ) hc1 ha_hc_mem
  have hUa_cut : CtSd.kap * |Ua| ≤ (rr ^ 2) ^ 2 / 16 := by
    have hden : 0 < CtSd.kap * lam ^ 2 := mul_pos hk0 (pow_pos hlam_pos 2)
    have h1 : CtSd.kap * |Ua| * lam ^ 2 = |a| := by
      dsimp [Ua]; rw [abs_div, abs_of_pos hden]
      calc CtSd.kap * (|a| / (CtSd.kap * lam ^ 2)) * lam ^ 2
          = (|a| / (CtSd.kap * lam ^ 2)) * (CtSd.kap * lam ^ 2) := by ring
        _ = |a| := div_mul_cancel₀ _ hden.ne'
    have ha16 : |a| ≤ p.s_cut ^ 2 / 16 := by linarith only [p.ha_sq, ha.le, sq_nonneg p.s_cut]
    rw [hsR] at ha16
    have h2 : (CtSd.kap * |Ua|) * lam ^ 2 ≤ ((rr ^ 2) ^ 2 / 16) * lam ^ 2 := by
      rw [h1]
      calc |a| ≤ (lam * rr ^ 2) ^ 2 / 16 := ha16
        _ = ((rr ^ 2) ^ 2 / 16) * lam ^ 2 := by ring
    exact le_of_mul_le_mul_right h2 (pow_pos hlam_pos 2)
  have hu_cut : CtSd.kap * |u| ≤ (rr ^ 2) ^ 2 / 16 := by
    have hu_rel : CtSd.kap * u * lam ^ 2 = a + c'⁻¹ * (d.ψ c' (a : ℂ)).re := by
      dsimp [u, HalfCubicData.uReal, HalfCubicData.aHat]
      rw [hlam2]
      simp only [CtSd.kap, CtAiry.kap, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
      have h2eq : (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by
        rw [← Real.rpow_add zero_lt_two]; norm_num
      have hceq : c' ^ (2 / 3 : ℝ) * c' ^ (-(2 / 3 : ℝ)) = 1 := by
        rw [← Real.rpow_add hcpos]; norm_num
      calc (2 : ℝ) ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c' ^ (2 / 3 : ℝ) *
            (a + c'⁻¹ * (d.ψ c' (a : ℂ)).re)) * c' ^ (-(2 / 3 : ℝ))
          = ((2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ))) * (c' ^ (2 / 3 : ℝ) * c' ^ (-(2 / 3 : ℝ))) *
              (a + c'⁻¹ * (d.ψ c' (a : ℂ)).re) := by ring
        _ = a + c'⁻¹ * (d.ψ c' (a : ℂ)).re := by rw [h2eq, hceq, one_mul, one_mul]
    have h1 : CtSd.kap * |u| * lam ^ 2 = |a + c'⁻¹ * (d.ψ c' (a : ℂ)).re| := by
      have h2 := congrArg abs hu_rel
      rw [abs_mul, abs_mul, abs_of_pos hk0, abs_of_pos (sq_pos_of_pos hlam_pos)] at h2
      exact h2
    have h2 : |a + c'⁻¹ * (d.ψ c' (a : ℂ)).re| ≤ p.s_cut ^ 2 / 16 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (inv_pos.mpr hcpos)]
      have hre : |(d.ψ c' (a : ℂ)).re| ≤ d.M_ψ := (Complex.abs_re_le_norm _).trans hψ_nm
      have ha32 : |a| ≤ p.s_cut ^ 2 / 32 := ha.le.trans p.ha_sq
      have hpm : c'⁻¹ * |(d.ψ c' (a : ℂ)).re| ≤ p.s_cut ^ 2 / 32 :=
        (mul_le_mul_of_nonneg_left hre (inv_nonneg.mpr hcpos.le)).trans hMψ_cut
      linarith
    rw [hsR] at h2; rw [← h1] at h2
    have h3 : (CtSd.kap * |u|) * lam ^ 2 ≤ ((rr ^ 2) ^ 2 / 16) * lam ^ 2 := by
      calc CtSd.kap * |u| * lam ^ 2 ≤ (lam * rr ^ 2) ^ 2 / 16 := h2
        _ = ((rr ^ 2) ^ 2 / 16) * lam ^ 2 := by ring
    exact le_of_mul_le_mul_right h3 (pow_pos hlam_pos 2)
  have hRcut1_rr : 1 ≤ rr ^ 2 := by rwa [hrr2]
  have hu_cut_d : CtSd.kap * |u| ≤ (p.s_cut / lam) ^ 2 / 16 := by rwa [← hrr2]
  have hRcut_R0_d : p.s_cut / lam < Rs d / lam := by rwa [← hrr2]
  let ch_cut : Chain3 (2 * rr ^ 2) (((rr ^ 2 : ℝ) : ℂ) * d6) := fsChain hRcut1_rr hRcut_lt hu_cut
  let ch_cut_d : Chain3 R₀ (((p.s_cut / lam : ℝ) : ℂ) * d6) := fsChain hRcut1 hRcut_R0_d hu_cut_d
  have hch_congr : fsOpCh ch_cut u (fun w => d.B c' a ((lam : ℂ) * w)) =
      fsOpCh ch_cut_d u (fun w => d.B c' a ((lam : ℂ) * w)) := by
    dsimp [ch_cut, ch_cut_d]; unfold fsOpCh Chain3.intE fsChain
    split_ifs <;> simp [Chain3.int, chainA, chainB, lineInt, hrr2]
  -- Complex symbol `gs` on `ball 0 (3 * p.s_cut)`
  let gs : ℂ → ℂ := fun z =>
    gwBaux prob hw c' z (a : ℂ) * Complex.exp (Complex.I * z * d.ψ c' (a : ℂ))
  have h3s_gp : 3 * p.s_cut < gp.r_s := p.h3s_lt.trans (half_lt_self gp.hrs)
  have hgs_diff : DifferentiableOn ℂ gs (ball 0 (3 * p.s_cut)) := by
    have hsub : ball (0 : ℂ) (3 * p.s_cut) ⊆ ball (0 : ℂ) gp.r_s := ball_subset_ball h3s_gp.le
    have hsub_v : ball (0 : ℂ) (3 * p.s_cut) ⊆ ball (0 : ℂ) virPoly.r_s :=
      hsub.trans (ball_subset_ball gp.hrs_le_vir)
    refine ((((gp.hG_s _ ha_gp_mem).mono hsub).mul
      ((virPoly.hEb_s c' hc1 _ ha_vir_mem).mono hsub_v)).mul
      ((virPoly.hW_s _ ha_vir_mem).mono hsub_v)).mul ?_
    exact Complex.differentiable_exp.comp_differentiableOn
      ((differentiableOn_id.const_mul Complex.I).mul_const _)
  have hgs_bd : ∀ z ∈ ball (0 : ℂ) (3 * p.s_cut), ‖gs z‖ ≤ Cb := by
    intro z hz
    have hz_gp : z ∈ ball (0 : ℂ) gp.r_s := ball_subset_ball h3s_gp.le hz
    have hz_vir : z ∈ ball (0 : ℂ) virPoly.r_s := ball_subset_ball gp.hrs_le_vir hz_gp
    have hG := gp.hG_bd z hz_gp (a : ℂ) ha_gp_mem
    have hEb : ‖virEb c' z (a : ℂ)‖ ≤ 1 + virPoly.K_b := by
      have h1 := virPoly.hEb_bd c' z (a : ℂ) hc1 hz_vir ha_vir_mem
      have hcinv : c'⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
      have hkb : virPoly.K_b * c'⁻¹ ≤ virPoly.K_b := by
        simpa using mul_le_mul_of_nonneg_left hcinv virPoly.hKb
      have htri := norm_sub_norm_le (virEb c' z (a : ℂ)) (1 : ℂ)
      rw [norm_one] at htri; linarith only [h1, hkb, htri]
    have hW := virPoly.hW_bd z hz_vir (a : ℂ) ha_vir_mem
    have hE_ψ : ‖Complex.exp (Complex.I * z * d.ψ c' (a : ℂ))‖ ≤ Real.exp (3 * p.s_cut * d.M_ψ) := by
      rw [Complex.norm_exp]; apply Real.exp_le_exp.2
      calc (Complex.I * z * d.ψ c' (a : ℂ)).re ≤ ‖Complex.I * z * d.ψ c' (a : ℂ)‖ := Complex.re_le_norm _
        _ = ‖z‖ * ‖d.ψ c' (a : ℂ)‖ := by rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
        _ ≤ (3 * p.s_cut) * d.M_ψ := mul_le_mul (mem_ball_zero_iff.mp hz).le hψ_nm (norm_nonneg _)
            (mul_pos (by norm_num) p.hs_pos).le
    dsimp [gs, Cb]; unfold gwBaux gwB
    rw [norm_mul, norm_mul, norm_mul]
    have h0 := mul_le_mul hG hEb (norm_nonneg _) gp.hMG0
    have h1 := mul_le_mul h0 hW (norm_nonneg _) (mul_nonneg gp.hMG0 (add_nonneg zero_le_one virPoly.hKb))
    exact mul_le_mul h1 hE_ψ (norm_nonneg _)
      (mul_nonneg (mul_nonneg gp.hMG0 (add_nonneg zero_le_one virPoly.hKb)) (by norm_num))
  -- Scale `C_scale`, real amplitude `B_τ`, and `T` properties
  obtain ⟨hx'_lo, hx'_im⟩ := p.hx'_min ha
  let x' : ℝ := (virXPrime (a : ℂ)).re
  have hqx'_ge : q₀ ≤ nullAmp prob x' := (hq_bds hx'_lo).1
  have hqx'_pos : 0 < nullAmp prob x' := lt_of_lt_of_le hq0_pos hqx'_ge
  let C_scale : ℂ := Complex.exp (Complex.I * (π : ℂ) / 4) *
    (((√(2 * c' / 3) * (nullAmp prob x')⁻¹ : ℝ)) : ℂ)
  have hCscale_norm : ‖C_scale‖ ≤ scaleMax * c' ^ (1 / 2 : ℝ) := by
    have hexp_n : ‖Complex.exp (Complex.I * (π : ℂ) / 4)‖ = 1 := by
      rw [show Complex.I * (π : ℂ) / 4 = (((π / 4 : ℝ) : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hsq_eq : √(2 * c' / 3) = √(2 / 3) * c' ^ (1 / 2 : ℝ) := by
      rw [show 2 * c' / 3 = (2 / 3) * c' by ring, Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow c']
    dsimp [C_scale, scaleMax]
    rw [norm_mul, hexp_n, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hsq_eq]
    have hinv_le : (nullAmp prob x')⁻¹ ≤ q₀⁻¹ := inv_anti₀ hq0_pos hqx'_ge
    calc √(2 / 3) * c' ^ (1 / 2 : ℝ) * (nullAmp prob x')⁻¹
        ≤ √(2 / 3) * c' ^ (1 / 2 : ℝ) * q₀⁻¹ := by gcongr
      _ = √(2 / 3) * q₀⁻¹ * c' ^ (1 / 2 : ℝ) := by ring
  let T : ℝ → ℝ := fun s => (virV (s : ℂ) (a : ℂ)).re
  let T1 : ℝ → ℝ := fun s => (deriv (fun σ => virV σ (a : ℂ)) (s : ℂ)).re
  obtain ⟨hT0, hT_s, hTpos, hv_lo_cut, hphi_real, hδ_at_cut, hm_th⟩ := p.hT_props ha
  let v₁ : ℝ := T p.s_cut
  have hv₁_pos : 0 < v₁ := hTpos p.s_cut ⟨p.hs_pos, by linarith only [p.hs_pos]⟩
  have hx'_lt_v1 : x' < edgeF v₁ := by
    have hpos_d : 0 < (4 * π / 3) * (edgeF v₁ - x') := p.hδ_pos.trans_le hδ_at_cut
    have h4pi : 0 < 4 * π / 3 := div_pos (mul_pos (by norm_num) Real.pi_pos) (by norm_num)
    linarith [(mul_pos_iff_of_pos_left h4pi).mp hpos_d]
  -- Real integral rewrite and split at `v₁`
  let B_τ : ℝ → ℂ := fun v => C_scale * gwKedgeAmp0Aux prob (c' ^ (-2 : ℝ)) v
  have hint_real : IntegrableOn (fun v => B_τ v * Complex.exp (Complex.I * ((c' * phiDual v x' : ℝ) : ℂ))) (Ioi 0) := by
    have h0 : IntegrableOn (fun v => Complex.exp (Complex.I * (π : ℂ) / 4) * ((√(2 * c' / 3) : ℝ) : ℂ) *
        (gwKedgeEpsIntegrand prob.w (nullAmp prob) c' (c' ^ (-2 : ℝ)) x' v *
          ((1 : ℂ) - 2 * Complex.I * (v : ℂ))⁻¹)) (Ioi 0) :=
      (gwKedge1Eps_integrable_and_tau_eq prob c' hε_mem hx'_lo).1.const_mul _
    refine h0.congr_fun (fun v _ => ?_) measurableSet_Ioi
    dsimp [B_τ, C_scale]; unfold gwKedgeEpsIntegrand gwKedgeAmp0Aux gwKedgeAmp0
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hqx'_pos.ne']
  have hint_Ioc : IntegrableOn (fun v => B_τ v * Complex.exp (Complex.I * ((c' * phiDual v x' : ℝ) : ℂ))) (Ioc 0 v₁) :=
    hint_real.mono_set Ioc_subset_Ioi_self
  have hint_Ioi : IntegrableOn (fun v => B_τ v * Complex.exp (Complex.I * ((c' * phiDual v x' : ℝ) : ℂ))) (Ioi v₁) :=
    hint_real.mono_set (Ioi_subset_Ioi hv₁_pos.le)
  have hsplit_int :
      Complex.exp (Complex.I * (π : ℂ) / 4) * ((√(2 * c' / 3) : ℝ) : ℂ) *
        ∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c' (c' ^ (-2 : ℝ)) x' v *
          ((1 : ℂ) - 2 * Complex.I * (v : ℂ))⁻¹ =
      (∫ v in (0 : ℝ)..v₁, B_τ v * Complex.exp (Complex.I * ((c' * phiDual v x' : ℝ) : ℂ))) +
        ∫ v in Ioi v₁, B_τ v * Complex.exp (Complex.I * ((c' * phiDual v x' : ℝ) : ℂ)) := by
    have heq_Ioi : Complex.exp (Complex.I * (π : ℂ) / 4) * ((√(2 * c' / 3) : ℝ) : ℂ) *
        ∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c' (c' ^ (-2 : ℝ)) x' v *
          ((1 : ℂ) - 2 * Complex.I * (v : ℂ))⁻¹ =
        ∫ v in Ioi (0 : ℝ), B_τ v * Complex.exp (Complex.I * ((c' * phiDual v x' : ℝ) : ℂ)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      dsimp [B_τ, C_scale]; unfold gwKedgeEpsIntegrand gwKedgeAmp0Aux gwKedgeAmp0
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hqx'_pos.ne']
    have huni : Ioi (0 : ℝ) = Ioc 0 v₁ ∪ Ioi v₁ := by
      ext v; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor
      · intro hv; exact le_or_gt v v₁ |>.imp (fun h => ⟨hv, h⟩) id
      · rintro (⟨h, _⟩ | h); exact h; exact hv₁_pos.trans h
    rw [heq_Ioi, huni, MeasureTheory.setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc hint_Ioi,
      intervalIntegral.integral_of_le hv₁_pos.le]
  -- Tail double-IBP on `gwKedgeAmp0Aux prob`
  obtain ⟨F1, F2, hOscB, hK0_bd, hK1_bd, hK2_bd, hL1_bd, hL2_bd⟩ := hOsc_spec hε_mem
  have hint_Bamp_Ioi : IntegrableOn (fun v => gwKedgeAmp0Aux prob (c' ^ (-2 : ℝ)) v *
      Complex.exp (Complex.I * ((c' * phiDual v x' : ℝ) : ℂ))) (Ioi v₁) := by
    have hCne : C_scale ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr (by positivity))
    have hi : IntegrableOn (fun v => C_scale⁻¹ * (B_τ v * Complex.exp (Complex.I * ((c' * phiDual v x' : ℝ) : ℂ)))) (Ioi v₁) :=
      hint_Ioi.const_mul C_scale⁻¹
    refine hi.congr_fun (fun v _ => ?_) measurableSet_Ioi
    dsimp [B_τ]; rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hCne, one_mul]
  obtain ⟨hibp_eq, _, hibp_norm⟩ := phiDual_tail_ibp2 p.hv_pos hv_lo_cut hcpos hx'_lt_v1 hOscB hint_Bamp_Ioi
  let ϕ1 : ℝ → ℝ := fun v => (4 * π / 3) * (edgeF v - x')
  let ϕ2 : ℝ → ℝ := fun v => (4 * π / 3) * edgeF' v
  let ϕ3 : ℝ → ℝ := fun v => (4 * π / 3) * edgeF'' v
  let B_τ' : ℝ → ℂ := fun v => C_scale * F1 v
  have htail_Bτ : ∫ v in Ioi v₁, B_τ v * Complex.exp (Complex.I * ((c' * phiDual v x' : ℝ) : ℂ)) =
      -(1 / (Complex.I * (c' : ℂ))) *
        (B_τ v₁ / (ϕ1 v₁ : ℂ) * Complex.exp (Complex.I * ((c' * phiDual v₁ x' : ℝ) : ℂ))) +
      (1 / (Complex.I * (c' : ℂ))) ^ 2 *
        (ibpH B_τ B_τ' ϕ1 ϕ2 v₁ / (ϕ1 v₁ : ℂ) * Complex.exp (Complex.I * ((c' * phiDual v₁ x' : ℝ) : ℂ))) +
      (1 / (Complex.I * (c' : ℂ))) ^ 2 * (C_scale *
        ∫ v in Ioi v₁, ibpQ (gwKedgeAmp0Aux prob (c' ^ (-2 : ℝ))) F1 F2 ϕ1 ϕ2 ϕ3 v *
          Complex.exp (Complex.I * ((c' * phiDual v x' : ℝ) : ℂ))) := by
    have hsc : ∫ v in Ioi v₁, B_τ v * Complex.exp (Complex.I * ((c' * phiDual v x' : ℝ) : ℂ)) =
        C_scale * ∫ v in Ioi v₁, gwKedgeAmp0Aux prob (c' ^ (-2 : ℝ)) v *
          Complex.exp (Complex.I * ((c' * phiDual v x' : ℝ) : ℂ)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_; dsimp [B_τ]; ring
    rw [hsc, hibp_eq]; dsimp [B_τ, B_τ', ibpH]; ring
  -- Verify `hBT` on `(0, 2 * p.s_cut]`
  have hBT : ∀ s ∈ Ioc (0 : ℝ) (2 * p.s_cut),
      (C_scale * gwKedgeAmp0Aux prob (c' ^ (-2 : ℝ)) (T s)) * ((T1 s : ℝ) : ℂ) =
      (((√(c' / π) : ℝ) : ℂ) * Complex.exp (Complex.I * (π / 4 : ℝ))) * csr (s : ℂ) * gs (s : ℂ) :=
    fun s hs => gw_kedge1_hBT prob hw hc2 hs.1 hx'_lo hx'_im
      (hT_s s ⟨hs.1.le, hs.2⟩).2.2.2.1 (hTpos s hs) (hm_th s hs).1 (hm_th s hs).2
  -- Call `kedge_head_seg_join`
  obtain ⟨R_head, hjoin_head, hRhead_bd⟩ := kedge_head_seg_join p.hs_pos p.hT1_lo hCb
    (fun hε v hv => gwKedgeAmp0Aux_differentiableAt prob hε hv) hc1 (ha.le.trans p.ha_sq)
    hT0 (fun s hs => ⟨(hT_s s hs).1, (hT_s s hs).2.1⟩) hTpos hv_lo_cut hphi_real
    hrr hrr1 hlam_pos hlam2 hlam3 hlc hRcut1 hrr2 hsR hRcut_lt hRcut1_rr hRcut_pow9 hRcut_pow3
    hUa_eq hUa_cut hu_cut hψ_im
    (fun z hz => by rw [gwHalfCubicAux_B_eq prob hw hc1 ha_hc_mem (hz.trans p.h3s_lt)])
    hgs_diff hgs_bd hBT hε_mem hOscB hint_Ioc
  set chint := ch_cut.intE u (fun w => csr w * d.B c' a ((lam : ℂ) * w))
  let N1 : ℂ := ((1 / √π : ℝ) : ℂ) * Complex.exp (Complex.I * (π / 4 : ℝ))
  set Qtail := ∫ v in Ioi v₁, ibpQ (gwKedgeAmp0Aux prob (c' ^ (-2 : ℝ))) F1 F2 ϕ1 ϕ2 ϕ3 v *
    Complex.exp (Complex.I * ((c' * phiDual v x' : ℝ) : ℂ))
  have hjoin : Complex.exp (Complex.I * (π : ℂ) / 4) * ((√(2 * c' / 3) : ℝ) : ℂ) *
      ∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c' (c' ^ (-2 : ℝ)) x' v *
        ((1 : ℂ) - 2 * Complex.I * (v : ℂ))⁻¹ =
      N1 * chint + (R_head + (1 / (Complex.I * (c' : ℂ))) ^ 2 * (C_scale * Qtail)) := by
    rw [hsplit_int, htail_Bτ]
    linear_combination hjoin_head
  have hfsOp : -(N1 * chint).re = fsOpCh ch_cut u (fun w => d.B c' a ((lam : ℂ) * w)) := by
    unfold fsOpCh; dsimp [N1, chint]; rw [mul_assoc, Complex.re_ofReal_mul]; ring
  set Rest := R_head + (1 / (Complex.I * (c' : ℂ))) ^ 2 * (C_scale * Qtail)
  have hdiff1 : gwKedge1Eps prob.w (nullAmp prob) c' (c' ^ (-2 : ℝ)) x' -
      fsOpCh ch_cut u (fun w => d.B c' a ((lam : ℂ) * w)) = -Rest.re := by
    unfold gwKedge1Eps
    have hre_lhs : -(√(2 * c' / 3)) * (Complex.exp (Complex.I * (π : ℂ) / 4) *
          ∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c' (c' ^ (-2 : ℝ)) x' v *
            ((1 : ℂ) - 2 * Complex.I * (v : ℂ))⁻¹).re =
        -(Complex.exp (Complex.I * (π : ℂ) / 4) * ((√(2 * c' / 3) : ℝ) : ℂ) *
          ∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c' (c' ^ (-2 : ℝ)) x' v *
            ((1 : ℂ) - 2 * Complex.I * (v : ℂ))⁻¹).re := by
      have he : Complex.exp (Complex.I * (π : ℂ) / 4) * ((√(2 * c' / 3) : ℝ) : ℂ) *
          ∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c' (c' ^ (-2 : ℝ)) x' v *
            ((1 : ℂ) - 2 * Complex.I * (v : ℂ))⁻¹ =
          ((√(2 * c' / 3) : ℝ) : ℂ) * (Complex.exp (Complex.I * (π : ℂ) / 4) *
          ∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c' (c' ^ (-2 : ℝ)) x' v *
            ((1 : ℂ) - 2 * Complex.I * (v : ℂ))⁻¹) := by ring
      rw [he, Complex.re_ofReal_mul]; ring
    rw [hre_lhs, hjoin, Complex.add_re, ← hfsOp]; ring
  have hRest_bd : ‖Rest‖ ≤ (C_seg + C_tail) * c' ^ (-(3 / 2 : ℝ)) := by
    have hIc2 : ‖(1 / (Complex.I * (c' : ℂ))) ^ 2‖ = c' ^ (-2 : ℝ) := by
      rw [norm_pow, norm_div, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hcpos, one_div, inv_pow,
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hcpos.le, Real.rpow_natCast]
    have hQtail_bd : ‖Qtail‖ ≤ tailQ := by
      refine hibp_norm.trans ?_
      have hδ_le : p.δ_lo ≤ ϕ1 v₁ := hδ_at_cut
      have h1 : hOscB.L2 / ϕ1 v₁ ^ 2 ≤ L2 / p.δ_lo ^ 2 :=
        div_le_div₀ hL2 hL2_bd (sq_pos_of_pos p.hδ_pos) (pow_le_pow_left₀ p.hδ_pos.le hδ_le 2)
      have h2 : (3 / 2 : ℝ) * hOscB.K1 / ϕ1 v₁ ^ 2 ≤ (3 / 2 : ℝ) * K1 / p.δ_lo ^ 2 :=
        div_le_div₀ (by positivity) (by linarith only [hK1_bd]) (sq_pos_of_pos p.hδ_pos)
          (pow_le_pow_left₀ p.hδ_pos.le hδ_le 2)
      have h3 : (1 / 2 : ℝ) * hOscB.K0 * (2 * π / edgeF' p.v_lo) / ϕ1 v₁ ^ 2 ≤
          (1 / 2 : ℝ) * K0 * (2 * π / edgeF' p.v_lo) / p.δ_lo ^ 2 :=
        div_le_div₀ (by positivity) (by
          have hpi : 0 < 2 * π / edgeF' p.v_lo := div_pos (mul_pos (by norm_num) Real.pi_pos) hF'v0
          nlinarith only [hpi, hK0_bd]) (sq_pos_of_pos p.hδ_pos) (pow_le_pow_left₀ p.hδ_pos.le hδ_le 2)
      have h4 : (4 * π / 3) * hOscB.K0 / ϕ1 v₁ ^ 3 ≤ (4 * π / 3) * K0 / p.δ_lo ^ 3 :=
        div_le_div₀ (by positivity) (by nlinarith only [Real.pi_pos, hK0_bd]) (pow_pos p.hδ_pos 3)
          (pow_le_pow_left₀ p.hδ_pos.le hδ_le 3)
      dsimp [tailQ]; linarith only [h1, h2, h3, h4]
    have hc_mul_pow : c' ^ (-2 : ℝ) * c' ^ (1 / 2 : ℝ) = c' ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add hcpos]; norm_num
    have ht4 : ‖(1 / (Complex.I * (c' : ℂ))) ^ 2 * (C_scale * Qtail)‖ ≤ C_tail * c' ^ (-(3 / 2 : ℝ)) := by
      rw [norm_mul, norm_mul, hIc2]
      calc c' ^ (-2 : ℝ) * (‖C_scale‖ * ‖Qtail‖)
          ≤ c' ^ (-2 : ℝ) * (scaleMax * c' ^ (1 / 2 : ℝ) * tailQ) := by gcongr
        _ = (scaleMax * tailQ) * (c' ^ (-2 : ℝ) * c' ^ (1 / 2 : ℝ)) := by ring
        _ = C_tail * c' ^ (-(3 / 2 : ℝ)) := by rw [hc_mul_pow]
    dsimp [Rest, C_seg]
    exact (norm_add_le _ _).trans (by linarith only [hRhead_bd, ht4])
  obtain ⟨hB_c, hB_bd⟩ := halfCubic_B_cont_and_bd d hc1 hlam_pos ha_hc_mem
  have hray := fsOpCh_ray_tail_le p.hs_pos hs_le_d hc1 hlam_pos hlc hRcut1 hRcut_R0_d hu_cut_d
    hRc1 hRcR hURc hMB_nn hB_c hB_bd
  rw [← hch_congr] at hray
  have h1 : |gwKedge1Eps prob.w (nullAmp prob) c' (c' ^ (-2 : ℝ)) x' -
      fsOpCh ch_cut u (fun w => d.B c' a ((lam : ℂ) * w))| ≤ (C_seg + C_tail) * c' ^ (-(3 / 2 : ℝ)) := by
    rw [hdiff1, abs_neg]
    exact (Complex.abs_re_le_norm Rest).trans hRest_bd
  have htri : |gwKedge1Eps prob.w (nullAmp prob) c' (c' ^ (-2 : ℝ)) x' -
      fsOpCh (fsChain hRc1 hRcR hURc) u (fun w => d.B c' a ((lam : ℂ) * w))| ≤
      |gwKedge1Eps prob.w (nullAmp prob) c' (c' ^ (-2 : ℝ)) x' -
        fsOpCh ch_cut u (fun w => d.B c' a ((lam : ℂ) * w))| +
      |fsOpCh (fsChain hRc1 hRcR hURc) u (fun w => d.B c' a ((lam : ℂ) * w)) -
        fsOpCh ch_cut u (fun w => d.B c' a ((lam : ℂ) * w))| := by
    refine (abs_sub_le _ (fsOpCh ch_cut u (fun w => d.B c' a ((lam : ℂ) * w))) _).trans_eq ?_
    congr 1; exact abs_sub_comm _ _
  calc _ ≤ (C_seg + C_tail) * c' ^ (-(3 / 2 : ℝ)) + C_ray * c' ^ (-(3 / 2 : ℝ)) :=
        htri.trans (add_le_add h1 hray)
    _ = (C_seg + C_tail + C_ray) * c' ^ (-(3 / 2 : ℝ)) := by ring

/-! ### 3. Coordinate inverse `lowerPhiInv` and exact matching `gwHalfCubic.uReal` -/

/-- Small-argument control of `lowerPhiInv phi` for any chart `phi`. -/
lemma lowerPhiInv_norm_lt_of_bound {phi : ℝ → ℂ → ℂ} {c R a_bd C_phi : ℝ} (hc_pos : 0 < c)
    (ha_pos : 0 < a_bd)
    (hc_big : 2 ^ (2 / 3 : ℝ) * (C_phi + 1) / (a_bd / 2) ≤ c)
    (hR_le : R ≤ (a_bd / 8) * c ^ (2 / 3 : ℝ))
    {z : ℂ} (hz : ‖z‖ ≤ R)
    (hφ_close : ‖phi c z - z‖ ≤ C_phi * c ^ (-(1 / 3 : ℝ))) :
    ‖lowerPhiInv phi c z‖ < a_bd := by
  have hscale_pos : 0 < (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) := by positivity
  have htri : ‖phi c z‖ ≤ ‖z‖ + C_phi * c ^ (-(1 / 3 : ℝ)) := by
    have h1 := norm_add_le (phi c z - z) z
    rw [sub_add_cancel] at h1
    linarith
  have hpow_mul : c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hc_pos]; simp
  have hpow_neg1 : c ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) = c⁻¹ := by
    rw [← Real.rpow_add hc_pos, show -(2 / 3 : ℝ) + -(1 / 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have h2pow_le : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 4 := by
    have h1 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    norm_num at h1; exact h1
  have h_inv_bd : (2 : ℝ) ^ (2 / 3 : ℝ) * C_phi * c⁻¹ < a_bd / 2 := by
    have hc_gt : 2 ^ (2 / 3 : ℝ) * C_phi / (a_bd / 2) < c := by
      have h1 : 2 ^ (2 / 3 : ℝ) * C_phi < 2 ^ (2 / 3 : ℝ) * (C_phi + 1) := by
        nlinarith [Real.rpow_pos_of_pos zero_lt_two (2 / 3 : ℝ)]
      have h2 : 2 ^ (2 / 3 : ℝ) * C_phi / (a_bd / 2) < 2 ^ (2 / 3 : ℝ) * (C_phi + 1) / (a_bd / 2) :=
        div_lt_div_of_pos_right h1 (by positivity)
      exact h2.trans_le hc_big
    rw [div_lt_iff₀ (by positivity)] at hc_gt
    rw [← div_eq_mul_inv, div_lt_iff₀ hc_pos]
    linarith
  unfold lowerPhiInv
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale_pos]
  calc ((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ))) * ‖phi c z‖
      ≤ ((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ))) * (R + C_phi * c ^ (-(1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left (htri.trans (by linarith)) hscale_pos.le
    _ ≤ ((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ))) *
          ((a_bd / 8) * c ^ (2 / 3 : ℝ) + C_phi * c ^ (-(1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) hscale_pos.le
    _ = (2 : ℝ) ^ (2 / 3 : ℝ) * (a_bd / 8) * (c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) +
          (2 : ℝ) ^ (2 / 3 : ℝ) * C_phi * (c ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ))) := by ring
    _ = (2 : ℝ) ^ (2 / 3 : ℝ) * (a_bd / 8) + (2 : ℝ) ^ (2 / 3 : ℝ) * C_phi * c⁻¹ := by
        rw [hpow_mul, hpow_neg1, mul_one]
    _ ≤ 4 * (a_bd / 8) + (2 : ℝ) ^ (2 / 3 : ℝ) * C_phi * c⁻¹ := by
        have : (2 : ℝ) ^ (2 / 3 : ℝ) * (a_bd / 8) ≤ 4 * (a_bd / 8) :=
          mul_le_mul_of_nonneg_right h2pow_le (by positivity)
        linarith
    _ < a_bd / 2 + a_bd / 2 := by linarith
    _ = a_bd := by ring

/-- Exact algebraic match `(gwHalfCubic prob prob.hw).uReal c (lowerPhiInv phi c (x : ℂ)).re = x`
and polydisc containment for the general-weight chart `phi = gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob)`
(hence also for `gwHalfCubicAux prob prob.hw`, which shares `ψ` and `r_a`). -/
theorem gwHalfCubic_uReal_lowerPhiInv (prob : FixedWeightProblem) :
    let hA := jetAmplitude_nullAmp prob
    let phi := gwPhi prob.w prob.hw hA
    let c1 := gwC1 prob.w prob.hw hA
    let d := gwHalfCubic prob prob.hw
    ∃ c_inv cu_max : ℝ, 2 ≤ c_inv ∧ 0 < cu_max ∧ cu_max ≤ c1 ∧
      ∀ {c R : ℝ}, c_inv ≤ c → 1 ≤ R → R ≤ cu_max * c ^ (2 / 3 : ℝ) →
        ∃ ρ : ℝ, R < ρ ∧
          DifferentiableOn ℂ (lowerPhiInv phi c) (ball 0 ρ) ∧
          (∀ z ∈ ball (0 : ℂ) ρ, lowerPhiInv phi c z ∈ ball (0 : ℂ) d.rAShrunk) ∧
          (∀ x : ℝ, |x| ≤ R → (lowerPhiInv phi c (x : ℂ)).im = 0) ∧
          (∀ x : ℝ, |x| ≤ R → d.uReal c (lowerPhiInv phi c (x : ℂ)).re = x) := by
  intro hA phi c1 d
  obtain ⟨cc, C_phi, hC_nn, hspec⟩ := generalWeight_lowerChart_WA prob.w prob.hw hA
  have hc1_pos : 0 < c1 := gwC1_pos prob.w prob.hw hA
  have hsh_pos : 0 < d.rAShrunk := d.rAShrunk_pos
  let cu_max : ℝ := min (min c1 (2 * c1 ^ 2)) (d.rAShrunk / 8)
  have hcu_pos : 0 < cu_max := lt_min (lt_min hc1_pos (by positivity)) (by positivity)
  have hcu_le : cu_max ≤ c1 := (min_le_left _ _).trans (min_le_left _ _)
  let c_inv : ℝ := max (max 2 cc) (2 ^ (2 / 3 : ℝ) * (C_phi + 1) / (d.rAShrunk / 4) + 1)
  have hc_inv_ge2 : 2 ≤ c_inv := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨c_inv, cu_max, hc_inv_ge2, hcu_pos, hcu_le, ?_⟩
  intro c R hc hR1 hR_le
  have hcc : cc ≤ c := hc.trans' ((le_max_right 2 cc).trans (le_max_left _ _))
  have hc2 : 2 ≤ c := hc_inv_ge2.trans hc
  have hc0 : 0 < c := by linarith
  have hc_big : 2 ^ (2 / 3 : ℝ) * (C_phi + 1) / (d.rAShrunk / 4) + 1 ≤ c :=
    hc.trans' (le_max_right _ _)
  obtain ⟨⟨ρ_ch, hρ_ch, hφ_diff⟩, hφ_im, hφ_close, hφ_inv, -⟩ := hspec c hcc
  let ρ : ℝ := min (R + 1) (2 * cu_max * c ^ (2 / 3 : ℝ))
  have hR_lt_2cu : R < 2 * cu_max * c ^ (2 / 3 : ℝ) := by
    have : 0 < cu_max * c ^ (2 / 3 : ℝ) := mul_pos hcu_pos (Real.rpow_pos_of_pos hc0 _)
    linarith
  have hR_lt_ρ : R < ρ := lt_min (by linarith) hR_lt_2cu
  have hρ_le_rmax : ρ ≤ lowerRmax c1 c := by
    refine (min_le_right _ _).trans ?_
    unfold lowerRmax
    have h2cu : 2 * cu_max ≤ 4 * c1 ^ 2 := by
      have : cu_max ≤ 2 * c1 ^ 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    exact mul_le_mul_of_nonneg_right h2cu (Real.rpow_nonneg hc0.le _)
  refine ⟨ρ, hR_lt_ρ, ?_, ?_, ?_, ?_⟩
  · exact (hφ_diff.mono (ball_subset_ball (hρ_le_rmax.trans hρ_ch.le))).const_mul _
  · intro z hz
    have hz_norm : ‖z‖ ≤ lowerRmax c1 c := (mem_ball_zero_iff.mp hz).le.trans hρ_le_rmax
    have hφ_bd := (hφ_close z hz_norm).1
    have htri : ‖phi c z‖ ≤ ‖z‖ + C_phi * c ^ (-(1 / 3 : ℝ)) := by
      have h1 := norm_add_le (phi c z - z) z
      rw [sub_add_cancel] at h1
      linarith
    have hscale_pos : 0 < (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) := by positivity
    have hpow_mul : c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hc0]; simp
    have hpow_neg1 : c ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) = c⁻¹ := by
      rw [← Real.rpow_add hc0, show -(2 / 3 : ℝ) + -(1 / 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    have hc_inv_bd : (2 : ℝ) ^ (2 / 3 : ℝ) * C_phi * c⁻¹ < d.rAShrunk / 4 := by
      have hc_lt : 2 ^ (2 / 3 : ℝ) * (C_phi + 1) / (d.rAShrunk / 4) < c := by linarith
      rw [div_lt_iff₀ (by positivity)] at hc_lt
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) := by positivity
      have hlt2 : (2 : ℝ) ^ (2 / 3 : ℝ) * C_phi < (d.rAShrunk / 4) * c := by linarith
      rw [← div_eq_mul_inv]
      exact (div_lt_iff₀ hc0).mpr (by linarith)
    have h2pow_lt : (2 : ℝ) ^ (5 / 3 : ℝ) ≤ 4 := by
      have : (2 : ℝ) ^ (5 / 3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      norm_num at this; exact this
    have hcu_part : (2 : ℝ) ^ (2 / 3 : ℝ) * (2 * cu_max) ≤ d.rAShrunk / 2 := by
      have h25 : (2 : ℝ) ^ (2 / 3 : ℝ) * 2 = (2 : ℝ) ^ (5 / 3 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one 2]
        rw [← Real.rpow_add zero_lt_two]; norm_num
      have hcu8 : cu_max ≤ d.rAShrunk / 8 := min_le_right _ _
      calc (2 : ℝ) ^ (2 / 3 : ℝ) * (2 * cu_max)
          = (2 : ℝ) ^ (5 / 3 : ℝ) * cu_max := by rw [← mul_assoc, h25]
        _ ≤ 4 * (d.rAShrunk / 8) := mul_le_mul h2pow_lt hcu8 hcu_pos.le (by norm_num)
        _ = d.rAShrunk / 2 := by ring
    have hz_2cu : ‖z‖ + C_phi * c ^ (-(1 / 3 : ℝ)) ≤ 2 * cu_max * c ^ (2 / 3 : ℝ) + C_phi * c ^ (-(1 / 3 : ℝ)) :=
      by linarith [(mem_ball_zero_iff.mp hz).le.trans (min_le_right (R + 1) (2 * cu_max * c ^ (2 / 3 : ℝ)))]
    rw [mem_ball_zero_iff]
    unfold lowerPhiInv
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale_pos]
    calc ((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ))) * ‖phi c z‖
        ≤ ((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ))) *
            (2 * cu_max * c ^ (2 / 3 : ℝ) + C_phi * c ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (htri.trans hz_2cu) hscale_pos.le
      _ = (2 : ℝ) ^ (2 / 3 : ℝ) * (2 * cu_max) * (c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) +
            (2 : ℝ) ^ (2 / 3 : ℝ) * C_phi * (c ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ))) := by ring
      _ = (2 : ℝ) ^ (2 / 3 : ℝ) * (2 * cu_max) + (2 : ℝ) ^ (2 / 3 : ℝ) * C_phi * c⁻¹ := by
          rw [hpow_mul, hpow_neg1, mul_one]
      _ < d.rAShrunk / 2 + d.rAShrunk / 4 := by linarith
      _ < d.rAShrunk := by linarith [hsh_pos]
  · intro x hx
    have hx_rmax : |x| ≤ lowerRmax c1 c := hx.trans (hR_lt_ρ.le.trans hρ_le_rmax)
    unfold lowerPhiInv
    rw [Complex.im_ofReal_mul, hφ_im x hx_rmax, mul_zero]
  · intro x hx
    have hx_rmax : |x| ≤ lowerRmax c1 c := hx.trans (hR_lt_ρ.le.trans hρ_le_rmax)
    have hre : (lowerPhiInv phi c (x : ℂ)).re =
        (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) * (phi c (x : ℂ)).re := by
      unfold lowerPhiInv; rw [Complex.re_ofReal_mul]
    rw [hre, gwHalfCubic_uReal_eq_gwUhat prob prob.hw hc2]
    exact hφ_inv x hx_rmax

/-! ### 4. Saddle coefficient bounds for `gwHalfCubic` and `virXPrime` pullback -/

private lemma gwHalfCubic_saddle_EO_bounds (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    let gp := gwPoly prob hw
    let d := gwHalfCubic prob hw
    (∀ n a, 1 ≤ n → a ∈ ball (0 : ℂ) d.r_a →
      ‖d.E n (-a) a - 1‖ ≤ (2 * (gp.M_G0 * virPoly.K_b)) * n⁻¹) ∧
    (∀ n a, 1 ≤ n → a ∈ ball (0 : ℂ) d.r_a →
      ‖d.O n (-a) a‖ ≤ ((2 / gwR0 prob hw) * (gp.M_G0 * virPoly.K_b)) * n⁻¹) := by
  intro gp d
  have hr₀ : 0 < gwR0 prob hw := half_pos gp.hrs
  have hr₀s : gwR0 prob hw < gp.r_s := half_lt_self gp.hrs
  have hbound : ∀ n a, 1 ≤ n → a ∈ ball (0 : ℂ) d.r_a →
      ‖d.E n (-a) a - 1‖ ≤ (2 * (gp.M_G0 * virPoly.K_b)) * n⁻¹ ∧
      ‖d.O n (-a) a‖ ≤ ((2 / gwR0 prob hw) * (gp.M_G0 * virPoly.K_b)) * n⁻¹ := by
    intro n a hn ha
    have ha_gp : a ∈ ball (0 : ℂ) gp.r_a := ball_subset_ball (min_le_left _ _) ha
    have hna_q : -a ∈ ball (0 : ℂ) (gwR0 prob hw ^ 2 / 2) := by
      rw [mem_ball_zero_iff, norm_neg]
      have : ‖a‖ < gwR0 prob hw ^ 2 / 4 := (mem_ball_zero_iff.mp ha).trans_le (min_le_right _ _)
      linarith [sq_pos_of_pos hr₀]
    have hdiff_B : ∀ ζ ∈ sphere (0 : ℂ) (gwR0 prob hw),
        ‖gwB prob hw n ζ a - gwPhaseFactor prob hw ζ a‖ ≤ gp.M_G0 * virPoly.K_b * n⁻¹ := fun ζ hζ => by
      have hζs : ζ ∈ ball (0 : ℂ) gp.r_s := by
        rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hζ]; exact hr₀s
      have hsub : gwB prob hw n ζ a - gwPhaseFactor prob hw ζ a =
          gwPhaseFactor prob hw ζ a * (virEb n ζ a - 1) := by unfold gwB; ring
      rw [hsub, norm_mul]
      have h1 := gp.hG_bd ζ hζs a ha_gp
      have h2 := virPoly.hEb_bd n ζ a hn (ball_subset_ball gp.hrs_le_vir hζs)
        (ball_subset_ball gp.hra_le_vir ha_gp)
      calc ‖gwPhaseFactor prob hw ζ a‖ * ‖virEb n ζ a - 1‖
          ≤ gp.M_G0 * (virPoly.K_b * n⁻¹) := mul_le_mul h1 h2 (norm_nonneg _) gp.hMG0
        _ = gp.M_G0 * virPoly.K_b * n⁻¹ := by ring
    have hGs : ContinuousOn (fun ζ => gwPhaseFactor prob hw ζ a) (sphere 0 (gwR0 prob hw)) :=
      (gp.hG_s a ha_gp).continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hr₀s))
    have hEbs : ContinuousOn (fun ζ => virEb n ζ a) (sphere 0 (gwR0 prob hw)) :=
      ((virPoly.hEb_s n hn a (ball_subset_ball gp.hra_le_vir ha_gp)).mono
        (ball_subset_ball gp.hrs_le_vir)).continuousOn.mono
        (sphere_subset_closedBall.trans (closedBall_subset_ball hr₀s))
    have hden_ne : ∀ ζ ∈ sphere (0 : ℂ) (gwR0 prob hw), ζ ^ 2 - (-a) ≠ 0 := fun ζ hζ h0 => by
      have hζn : ‖ζ‖ = gwR0 prob hw := mem_sphere_zero_iff_norm.mp hζ
      have h1 : ‖ζ ^ 2‖ = gwR0 prob hw ^ 2 := by rw [norm_pow, hζn]
      have h2 : ‖-a‖ < gwR0 prob hw ^ 2 / 2 := mem_ball_zero_iff.mp hna_q
      have := congrArg norm (sub_eq_zero.mp h0)
      linarith [sq_pos_of_pos hr₀]
    have hkerE : ContinuousOn (fun ζ : ℂ => ζ / (ζ ^ 2 - (-a))) (sphere 0 (gwR0 prob hw)) :=
      continuousOn_id.div ((continuousOn_id.pow 2).sub continuousOn_const) hden_ne
    have hkerO : ContinuousOn (fun ζ : ℂ => -Complex.I / (ζ ^ 2 - (-a))) (sphere 0 (gwR0 prob hw)) :=
      continuousOn_const.div ((continuousOn_id.pow 2).sub continuousOn_const) hden_ne
    have hsub_E_eq : d.E n (-a) a - evenCauchy (gwPhaseFactor prob hw) (gwR0 prob hw) (-a) a =
        evenCauchy (fun ζ a' => gwB prob hw n ζ a' - gwPhaseFactor prob hw ζ a') (gwR0 prob hw) (-a) a := by
      change evenCauchy (gwB prob hw n) (gwR0 prob hw) (-a) a -
          evenCauchy (gwPhaseFactor prob hw) (gwR0 prob hw) (-a) a = _
      unfold evenCauchy
      have hi1 : CircleIntegrable (fun ζ => (ζ / (ζ ^ 2 - (-a))) • gwB prob hw n ζ a) 0 (gwR0 prob hw) :=
        (hkerE.smul (hGs.mul hEbs)).circleIntegrable hr₀.le
      have hi2 : CircleIntegrable (fun ζ => (ζ / (ζ ^ 2 - (-a))) • gwPhaseFactor prob hw ζ a) 0 (gwR0 prob hw) :=
        (hkerE.smul hGs).circleIntegrable hr₀.le
      rw [← smul_sub, ← circleIntegral.integral_sub hi1 hi2]
      congr 1; apply circleIntegral.integral_congr hr₀.le; intro ζ _; dsimp only; rw [smul_sub]
    have hsub_O_eq : d.O n (-a) a - oddCauchy (gwPhaseFactor prob hw) (gwR0 prob hw) (-a) a =
        oddCauchy (fun ζ a' => gwB prob hw n ζ a' - gwPhaseFactor prob hw ζ a') (gwR0 prob hw) (-a) a := by
      change oddCauchy (gwB prob hw n) (gwR0 prob hw) (-a) a -
          oddCauchy (gwPhaseFactor prob hw) (gwR0 prob hw) (-a) a = _
      unfold oddCauchy
      have hi1 : CircleIntegrable (fun ζ => (-Complex.I / (ζ ^ 2 - (-a))) • gwB prob hw n ζ a) 0 (gwR0 prob hw) :=
        (hkerO.smul (hGs.mul hEbs)).circleIntegrable hr₀.le
      have hi2 : CircleIntegrable (fun ζ => (-Complex.I / (ζ ^ 2 - (-a))) • gwPhaseFactor prob hw ζ a) 0 (gwR0 prob hw) :=
        (hkerO.smul hGs).circleIntegrable hr₀.le
      rw [← smul_sub, ← circleIntegral.integral_sub hi1 hi2]
      congr 1; apply circleIntegral.integral_congr hr₀.le; intro ζ _; dsimp only; rw [smul_sub]
    obtain ⟨hE1, hO0⟩ := gwPhaseFactor_even_odd_saddle prob hw ha
    constructor
    · rw [← hE1, hsub_E_eq]
      exact (evenCauchy_norm_le' hr₀ hna_q hdiff_B).trans_eq (by ring)
    · have : d.O n (-a) a = d.O n (-a) a - oddCauchy (gwPhaseFactor prob hw) (gwR0 prob hw) (-a) a := by
        rw [hO0, sub_zero]
      rw [this, hsub_O_eq]
      exact (oddCauchy_norm_le hr₀ hna_q hdiff_B).trans_eq (by ring)
  exact ⟨fun n a hn ha => (hbound n a hn ha).1, fun n a hn ha => (hbound n a hn ha).2⟩

private lemma virXPrime_lowerPhiInv_props (phi : ℝ → ℂ → ℂ) :
    ∃ r_x : ℝ, 0 < r_x ∧
      ∀ {c x : ℝ}, 2 ≤ c → ‖lowerPhiInv phi c (x : ℂ)‖ < r_x → (lowerPhiInv phi c (x : ℂ)).im = 0 →
        (phi c (x : ℂ)).im = 0 →
        ContinuousAt virXPrime (((lowerPhiInv phi c (x : ℂ)).re : ℝ) : ℂ) ∧
        xiStar / 2 ≤ (virXPrime (((lowerPhiInv phi c (x : ℂ)).re : ℝ) : ℂ)).re ∧
        (virXPrime (((lowerPhiInv phi c (x : ℂ)).re : ℝ) : ℂ)).im = 0 ∧
        (virXPrime (((lowerPhiInv phi c (x : ℂ)).re : ℝ) : ℂ)).re =
          √(3 * virasoroDeltaChart c ((phi c (x : ℂ)).re) / c) := by
  have hev_re : ∀ᶠ a : ℂ in 𝓝 (0 : ℂ), xiStar / 2 ≤ (virXPrime a).re := by
    have hc := Complex.continuous_re.continuousAt.comp contDiffAt_virXPrime.continuousAt
    have h0 : xiStar / 2 < (virXPrime 0).re := by
      rw [virXPrime_zero, Complex.ofReal_re]; linarith [xiStar_pos]
    exact (hc.eventually (isOpen_Ioi.mem_nhds h0)).mono fun _ h => h.le
  have hev_an : ∀ᶠ a : ℂ in 𝓝 (0 : ℂ), ContinuousAt virXPrime a := by
    obtain ⟨u, hu_nhds, hu_cd⟩ := contDiffAt_virXPrime.contDiffOn (m := 0) (by simp) (fun h => by simp at h)
    have hu_cont : ContinuousOn virXPrime u := contDiffOn_zero.mp hu_cd
    filter_upwards [interior_mem_nhds.mpr hu_nhds] with a ha
    exact (hu_cont a (interior_subset ha)).continuousAt (mem_nhds_iff.mpr ⟨interior u, interior_subset, isOpen_interior, ha⟩)
  obtain ⟨r_x, hr_x, h_spec⟩ := Metric.eventually_nhds_iff_ball.mp
    (hev_an.and (hev_re.and (virXPrime_conj.and virXPrime_eq_virasoroXiInf)))
  refine ⟨r_x, hr_x, fun {c x} hc hnorm him_inv him_phi => ?_⟩
  have hc0 : 0 < c := by linarith
  set a : ℝ := (lowerPhiInv phi c (x : ℂ)).re
  have ha_c : (a : ℂ) = lowerPhiInv phi c (x : ℂ) := Complex.ext rfl him_inv.symm
  have ha_ball : (a : ℂ) ∈ ball (0 : ℂ) r_x := by rwa [mem_ball_zero_iff, ha_c]
  obtain ⟨hca, hre_ge, hconj, hxi⟩ := h_spec (a : ℂ) ha_ball
  have hx_im : (virXPrime (a : ℂ)).im = 0 := by
    have h1 := hconj
    rw [Complex.conj_ofReal] at h1
    exact Complex.conj_eq_iff_im.mp h1.symm
  have hx_pos : 0 < (virXPrime (a : ℂ)).re := lt_of_lt_of_le (half_pos xiStar_pos) hre_ge
  refine ⟨hca, hre_ge, hx_im, ?_⟩
  set ut : ℝ := (phi c (x : ℂ)).re
  have hut_c : (ut : ℂ) = phi c (x : ℂ) := Complex.ext rfl him_phi.symm
  have hmul : (((2 : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * (a : ℂ) =
      (ut : ℂ) * ((c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) := by
    rw [ha_c]; unfold lowerPhiInv; rw [← hut_c]
    have h2 : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add zero_lt_two]; simp
    calc (((2 : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) *
          ((((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * (ut : ℂ))
        = ((((2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * (ut : ℂ) := by
          push_cast; ring
      _ = (ut : ℂ) * ((c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) := by
          rw [h2, one_mul]; ring
  have hxi_re : ((virXPrime (a : ℂ)).re) ^ 2 / 3 = (virasoroXiChartC c (ut : ℂ)).re := by
    have hsq : virXPrime (a : ℂ) = (((virXPrime (a : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl hx_im
    have hre := congrArg Complex.re hxi
    rw [hmul] at hre
    change (virXPrime (a : ℂ) ^ 2 / 3).re = (virasoroXiChartC c (ut : ℂ)).re at hre
    rw [hsq, ← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_re] at hre
    exact hre
  have hdelta_eq : 3 * virasoroDeltaChart c ut / c = ((virXPrime (a : ℂ)).re) ^ 2 := by
    unfold virasoroDeltaChart
    have hc_ne : c ≠ 0 := hc0.ne'
    calc 3 * (c * (virasoroXiChartC c (ut : ℂ)).re) / c
        = 3 * (virasoroXiChartC c (ut : ℂ)).re := by field_simp
      _ = 3 * (((virXPrime (a : ℂ)).re) ^ 2 / 3) := by rw [← hxi_re]
      _ = ((virXPrime (a : ℂ)).re) ^ 2 := by ring
  rw [hdelta_eq, Real.sqrt_sq hx_pos.le]

private lemma gw_chain_conds_of_radius {d : HalfCubicData} {c R : ℝ}
    (hs1_pos : 0 < d.s₁) (hc_pos : 0 < c) (hc_s1 : d.s₁ ^ (-3 : ℝ) < c)
    (hR_kap : R ≤ (d.s₁ ^ 2 / (16 * CtSd.kap)) * c ^ (2 / 3 : ℝ))
    {x : ℝ} (hx : |x| ≤ R) :
    1 ≤ d.s₁ / c ^ (-(1 / 3 : ℝ)) ∧
    d.s₁ / c ^ (-(1 / 3 : ℝ)) < Rs d / c ^ (-(1 / 3 : ℝ)) ∧
    CtSd.kap * |x| ≤ (d.s₁ / c ^ (-(1 / 3 : ℝ))) ^ 2 / 16 := by
  have hlam_pos : 0 < c ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hc_pos _
  have hs1_cubed : 1 ≤ (d.s₁ / c ^ (-(1 / 3 : ℝ))) ^ (3 : ℕ) := by
    have hc_pow : (c ^ (-(1 / 3 : ℝ))) ^ (3 : ℕ) = c⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le]
      norm_num [Real.rpow_neg_one]
    rw [div_pow, hc_pow, div_inv_eq_mul]
    have hlt : d.s₁ ^ (-3 : ℝ) = (d.s₁ ^ (3 : ℕ))⁻¹ := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs1_pos.le, Real.rpow_natCast]
    rw [hlt] at hc_s1
    have h1 : (d.s₁ ^ (3 : ℕ))⁻¹ < c := hc_s1
    rw [inv_lt_iff_one_lt_mul₀ (pow_pos hs1_pos 3), mul_comm] at h1
    exact h1.le
  have hR1 : 1 ≤ d.s₁ / c ^ (-(1 / 3 : ℝ)) := by
    by_contra hlt
    have hlt' : d.s₁ / c ^ (-(1 / 3 : ℝ)) < 1 := lt_of_not_ge hlt
    have hpow : (d.s₁ / c ^ (-(1 / 3 : ℝ))) ^ (3 : ℕ) < 1 ^ (3 : ℕ) :=
      pow_lt_pow_left₀ hlt' (div_nonneg hs1_pos.le hlam_pos.le) (by norm_num)
    norm_num at hpow
    linarith
  have hss : d.s₁ < Rs d := (radii_chain d).2.2.2.2.2.2.2.2.2.1
  have hRR : d.s₁ / c ^ (-(1 / 3 : ℝ)) < Rs d / c ^ (-(1 / 3 : ℝ)) :=
    div_lt_div_of_pos_right hss hlam_pos
  have hRc_sq : (d.s₁ / c ^ (-(1 / 3 : ℝ))) ^ 2 = d.s₁ ^ 2 * c ^ (2 / 3 : ℝ) := by
    rw [div_pow, ← Real.rpow_natCast (c ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul hc_pos.le]
    have h1 : (-(1 / 3 : ℝ) : ℝ) * ((2 : ℕ) : ℝ) = -(2 / 3 : ℝ) := by norm_num
    rw [h1, Real.rpow_neg hc_pos.le, div_inv_eq_mul]
  have hkap_pos : 0 < CtSd.kap := by unfold CtSd.kap CtAiry.kap; positivity
  have hUR : CtSd.kap * |x| ≤ (d.s₁ / c ^ (-(1 / 3 : ℝ))) ^ 2 / 16 := by
    rw [hRc_sq]
    calc CtSd.kap * |x| ≤ CtSd.kap * R := mul_le_mul_of_nonneg_left hx hkap_pos.le
      _ ≤ CtSd.kap * ((d.s₁ ^ 2 / (16 * CtSd.kap)) * c ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hR_kap hkap_pos.le
      _ = (d.s₁ ^ 2 * c ^ (2 / 3 : ℝ)) / 16 := by field_simp [hkap_pos.ne']
  exact ⟨hR1, hRR, hUR⟩

private lemma gw_kedge_pullback_continuous (prob : FixedWeightProblem) {phi : ℝ → ℂ → ℂ} {c R ρ : ℝ}
    (hc_pos : 0 < c) (hc_2 : 2 ≤ c) (hRρ : R < ρ)
    (hInv_d : DifferentiableOn ℂ (lowerPhiInv phi c) (ball 0 ρ))
    (hX_c : ∀ x : ℝ, |x| ≤ R → ContinuousAt virXPrime (((lowerPhiInv phi c (x : ℂ)).re : ℝ) : ℂ))
    (hX_ge : ∀ x : ℝ, |x| ≤ R → xiStar / 2 ≤ (virXPrime (((lowerPhiInv phi c (x : ℂ)).re : ℝ) : ℂ)).re)
    (hX_eq : ∀ x : ℝ, |x| ≤ R → (virXPrime (((lowerPhiInv phi c (x : ℂ)).re : ℝ) : ℂ)).re =
        √(3 * virasoroDeltaChart c ((phi c (x : ℂ)).re) / c)) :
    let xR : ℝ → ℝ := fun x => √(3 * virasoroDeltaChart c ((phi c (x : ℂ)).re) / c)
    ContinuousOn (fun x => gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x)) (Icc (-R) R) ∧
    ContinuousOn (fun x => gwKedge1Eps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x)) (Icc (-R) R) := by
  intro xR
  have hε_mem : c ^ (-2 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := by
    refine ⟨Real.rpow_pos_of_pos hc_pos _, ?_⟩
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hc_pos.le, Real.rpow_natCast]
    have h4 : (4 : ℝ) ≤ c ^ 2 := by nlinarith only [hc_2]
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
    linarith only [h4]
  have hk0_c := continuousOn_gwKedgeEps prob (c := c) hε_mem
  have hk1_c := continuousOn_gwKedge1Eps prob (c := c) hε_mem
  have ha_cont : ContinuousOn (fun x : ℝ => (lowerPhiInv phi c (x : ℂ)).re) (Icc (-R) R) :=
    Complex.continuous_re.continuousOn.comp
      (hInv_d.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx => by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        exact (abs_le.2 hx).trans_lt hRρ) (mapsTo_univ _ _)
  have hxprime_cont : ContinuousOn (fun x : ℝ =>
      (virXPrime (((lowerPhiInv phi c (x : ℂ)).re : ℝ) : ℂ)).re) (Icc (-R) R) := fun x hx => by
    have hax : |x| ≤ R := abs_le.2 hx
    have hc_at : ContinuousAt (fun r : ℝ => (virXPrime (r : ℂ)).re) ((lowerPhiInv phi c (x : ℂ)).re) :=
      (Complex.continuous_re.continuousAt.comp (hX_c x hax)).comp Complex.continuous_ofReal.continuousAt
    exact ContinuousAt.comp_continuousWithinAt (g := fun r : ℝ => (virXPrime (r : ℂ)).re) hc_at (ha_cont x hx)
  have hxR_cont : ContinuousOn xR (Icc (-R) R) := hxprime_cont.congr fun x hx => (hX_eq x (abs_le.2 hx)).symm
  have hxR_maps : MapsTo xR (Icc (-R) R) (Ici (xiStar / 2)) := fun x hx => by
    have hax : |x| ≤ R := abs_le.2 hx
    change xiStar / 2 ≤ xR x
    dsimp only [xR]
    rw [← hX_eq x hax]
    exact hX_ge x hax
  exact ⟨hk0_c.comp hxR_cont hxR_maps, hk1_c.comp hxR_cont hxR_maps⟩

/-! ### 5. Main General-Weight Theorem `gw_kedge_signed` (`cts:Kedge-signed`, `ctu:five`) -/

/-- **General-weight signed CFU pairing `cts:Kedge-signed` (`ctu:five` lower half)**:
for arbitrary `prob : FixedWeightProblem`, unconditional signed CFU pairing estimates on `[-R, R]`
(`cl c^{2/3} ≤ R ≤ cu_sign c^{2/3}`) against real-symmetric holomorphic `F * b` for both
`gwKedgeEps prob.w (nullAmp prob) c (c^{-2}) (xR u) - fsK u` and
`c⁻¹ * gwKedge1Eps prob.w (nullAmp prob) c (c^{-2}) (xR u)`, where
`xR(u) = √(3 Δ_c(gwPhi ... c u) / c)`. -/
theorem gw_kedge_signed (prob : FixedWeightProblem) :
    let hA := jetAmplitude_nullAmp prob
    let phi := gwPhi prob.w prob.hw hA
    let c1 := gwC1 prob.w prob.hw hA
    ∃ cu_sign : ℝ, 0 < cu_sign ∧ cu_sign ≤ c1 ∧
      ∀ {cl : ℝ}, 0 < cl →
        ∃ c_sign C_eta C_rem C_ext : ℝ, 10000 ≤ c_sign ∧ 0 ≤ C_eta ∧ 0 ≤ C_rem ∧ 0 ≤ C_ext ∧
          ∀ {c R ρ Bn MF : ℝ} {F b : ℂ → ℂ},
            c_sign ≤ c → 1 ≤ R → R < ρ →
            cl * c ^ (2 / 3 : ℝ) ≤ R → R ≤ cu_sign * c ^ (2 / 3 : ℝ) → 0 ≤ Bn →
            DifferentiableOn ℂ F (ball 0 ρ) → DifferentiableOn ℂ b (ball 0 ρ) →
            (∀ x : ℝ, |x| ≤ R → (F (x : ℂ)).im = 0) →
            (∀ x : ℝ, |x| ≤ R → (b (x : ℂ)).im = 0) →
            (∀ z ∈ closedBall (0 : ℂ) R, ‖b z‖ ≤ Bn) →
            (∫ x in (-R)..R, ‖F (x : ℂ)‖ ≤ MF) →
            (let etaF := ∫ θ in (0 : ℝ)..π, R * ‖F (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ)
             let xR : ℝ → ℝ := fun x => √(3 * virasoroDeltaChart c ((phi c (x : ℂ)).re) / c)
             |∫ x in (-R)..R, (F (x : ℂ)).re * (b (x : ℂ)).re *
                 (gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x) - fsK x)| ≤
               Bn * (C_eta * c⁻¹ * etaF + (C_rem * c ^ (-(5 / 3 : ℝ)) + C_ext * c ^ (-(3 / 2 : ℝ))) * MF) ∧
             |∫ x in (-R)..R, (F (x : ℂ)).re * (b (x : ℂ)).re *
                 (c⁻¹ * gwKedge1Eps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x))| ≤
               Bn * (C_eta * c⁻¹ * etaF + (C_rem * c ^ (-(5 / 3 : ℝ)) + C_ext * c ^ (-(5 / 2 : ℝ))) * MF)) := by
  intro hA phi c1
  let d := gwHalfCubic prob prob.hw
  let dAux := gwHalfCubicAux prob prob.hw
  let gp := gwPoly prob prob.hw
  obtain ⟨c_inv, cu_max, hc_inv_ge2, hcu_pos, hcu_le, hPhiInv⟩ := gwHalfCubic_uReal_lowerPhiInv prob
  obtain ⟨a_cut, c₀, C_ext0, ha_pos, _ha_sh, hc0_2, hc0_n, hC0_nn, hSaddle0⟩ := gw_kedge_saddle prob prob.hw
  obtain ⟨a_cut1, c₀1, C_ext1, ha1_pos, _ha1_sh, hc01_2, hc01_n, hC1_nn, hSaddle1⟩ := gw_kedge1_saddle prob prob.hw
  obtain ⟨cc_ch, C_phi, hCphi_nn, hCh⟩ := generalWeight_lowerChart_WA prob.w prob.hw hA
  obtain ⟨r_x, hr_x, hXProps⟩ := virXPrime_lowerPhiInv_props phi
  have hs1_pos : 0 < d.s₁ := d.hs₁
  have hc1_pos : 0 < c1 := gwC1_pos prob.w prob.hw hA
  let a_bd : ℝ := min (min a_cut a_cut1) r_x
  have ha_bd_pos : 0 < a_bd := lt_min (lt_min ha_pos ha1_pos) hr_x
  let cu_sign : ℝ := min (min cu_max (4 * c1 ^ 2)) (min (a_bd / 8) (d.s₁ ^ 2 / (16 * CtSd.kap)))
  have hkap_pos : 0 < CtSd.kap := by unfold CtSd.kap CtAiry.kap; positivity
  have hcu_sign_pos : 0 < cu_sign :=
    lt_min (lt_min hcu_pos (by positivity)) (lt_min (by positivity) (by positivity))
  have hcu_sign_le : cu_sign ≤ c1 := ((min_le_left _ _).trans (min_le_left _ _)).trans hcu_le
  refine ⟨cu_sign, hcu_sign_pos, hcu_sign_le, fun {cl} hcl => ?_⟩
  have hKE_nn : 0 ≤ 2 * (gp.M_G0 * virPoly.K_b) := by have := gp.hMG0; have := virPoly.hKb; positivity
  have hKO_nn : 0 ≤ (2 / gwR0 prob prob.hw) * (gp.M_G0 * virPoly.K_b) := by
    have hr0 : 0 < gwR0 prob prob.hw := half_pos gp.hrs
    have := gp.hMG0; have := virPoly.hKb; positivity
  obtain ⟨hE_sad, hO_sad⟩ := gwHalfCubic_saddle_EO_bounds prob prob.hw
  obtain ⟨C_eta0, C_rem0, hCe0, hCr0, hPair0⟩ :=
    fs_pairing_principal d hKE_nn hKO_nn hE_sad hO_sad (cu := cu_sign) hcl hC0_nn
  obtain ⟨M_C1, M_T1, C_rem1, hMC1, hMT1, hCr1, hAux⟩ := fs_aux dAux
  let C_eta1 : ℝ := 12 * M_C1 + 32 * cu_sign ^ (1 / 2 : ℝ) * M_T1
  have hCe1 : 0 ≤ C_eta1 := by dsimp [C_eta1]; positivity
  let c_s₁ : ℝ := d.s₁ ^ (-3 : ℝ) + 1
  let c_inv_big : ℝ := 2 ^ (2 / 3 : ℝ) * (C_phi + 1) / (a_bd / 2) + 1
  let c_sign : ℝ := max (max 10000 (max c_inv cc_ch))
    (max (max c₀ c₀1) (max c_s₁ c_inv_big))
  have hcs_10000 : 10000 ≤ c_sign := (le_max_left _ _).trans (le_max_left _ _)
  let C_eta := max C_eta0 C_eta1
  let C_rem := max C_rem0 C_rem1
  let C_ext := max C_ext0 C_ext1
  refine ⟨c_sign, C_eta, C_rem, C_ext, hcs_10000, le_max_of_le_left hCe0, le_max_of_le_left hCr0,
    le_max_of_le_left hC0_nn, fun {c R ρ Bn MF F b} hc hR1 hRρ hRlo hRhi hBn hFd hbd hFr hbr hb_bd hMF => ?_⟩
  have hc_10000 : 10000 ≤ c := hcs_10000.trans hc
  have hc_pos : 0 < c := by linarith only [hc_10000]
  have hc_1 : 1 ≤ c := by linarith only [hc_10000]
  have hc_inv : c_inv ≤ c := ((le_max_left c_inv cc_ch).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hc)
  have hc_ch : cc_ch ≤ c := ((le_max_right c_inv cc_ch).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hc)
  have hc_c0 : c₀ ≤ c := ((le_max_left c₀ c₀1).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hc)
  have hc_c01 : c₀1 ≤ c := ((le_max_right c₀ c₀1).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hc)
  have hc_s1 : c_s₁ ≤ c := ((le_max_left c_s₁ c_inv_big).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hc)
  have hc_ibig : c_inv_big ≤ c := ((le_max_right c_s₁ c_inv_big).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hc)
  have hR_le_cu : R ≤ cu_max * c ^ (2 / 3 : ℝ) :=
    hRhi.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _))
      (Real.rpow_nonneg hc_pos.le _))
  have hR_le_rmax : R ≤ lowerRmax c1 c := by
    unfold lowerRmax
    exact hRhi.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _))
      (Real.rpow_nonneg hc_pos.le _))
  have hR_le_a : R ≤ (a_bd / 8) * c ^ (2 / 3 : ℝ) :=
    hRhi.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
      (Real.rpow_nonneg hc_pos.le _))
  have hR_le_kap : R ≤ (d.s₁ ^ 2 / (16 * CtSd.kap)) * c ^ (2 / 3 : ℝ) :=
    hRhi.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
      (Real.rpow_nonneg hc_pos.le _))
  obtain ⟨ρ_inv, hRρ_inv, hInv_d, hInv_sh, hInv_im, hInv_u⟩ := hPhiInv hc_inv hR1 hR_le_cu
  obtain ⟨_, _, hφ_close, _, _⟩ := hCh c hc_ch
  have hφ_im : ∀ x : ℝ, |x| ≤ R → (phi c (x : ℂ)).im = 0 := fun x hx => by
    have h1 : (lowerPhiInv phi c (x : ℂ)).im = 0 := hInv_im x hx
    unfold lowerPhiInv at h1
    rw [Complex.im_ofReal_mul] at h1
    have hsc : (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) ≠ 0 := by positivity
    exact (mul_eq_zero.mp h1).resolve_left hsc
  have hAx_lt : ∀ x : ℝ, |x| ≤ R → ‖lowerPhiInv phi c (x : ℂ)‖ < a_bd := fun x hx => by
    have hzx : ‖(x : ℂ)‖ ≤ R := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx
    exact lowerPhiInv_norm_lt_of_bound hc_pos ha_bd_pos (by dsimp [c_inv_big] at hc_ibig; linarith) hR_le_a hzx
      (hφ_close (x : ℂ) (hzx.trans hR_le_rmax)).1
  have hc2 : 2 ≤ c := by linarith only [hc_10000]
  have hX_all : ∀ x : ℝ, |x| ≤ R →
      ContinuousAt virXPrime (((lowerPhiInv phi c (x : ℂ)).re : ℝ) : ℂ) ∧
      xiStar / 2 ≤ (virXPrime (((lowerPhiInv phi c (x : ℂ)).re : ℝ) : ℂ)).re ∧
      (virXPrime (((lowerPhiInv phi c (x : ℂ)).re : ℝ) : ℂ)).im = 0 ∧
      (virXPrime (((lowerPhiInv phi c (x : ℂ)).re : ℝ) : ℂ)).re =
        √(3 * virasoroDeltaChart c ((phi c (x : ℂ)).re) / c) := fun x hx =>
    hXProps hc2 ((hAx_lt x hx).trans_le (min_le_right _ _)) (hInv_im x hx) (hφ_im x hx)
  set xR : ℝ → ℝ := fun x => √(3 * virasoroDeltaChart c ((phi c (x : ℂ)).re) / c)
  have hR_nn : 0 ≤ R := by linarith only [hR1]
  obtain ⟨hk0_c, hk1_c⟩ := gw_kedge_pullback_continuous prob hc_pos hc2 (lt_min hRρ hRρ_inv)
    (hInv_d.mono (ball_subset_ball (min_le_right _ _)))
    (fun x hx => (hX_all x hx).1) (fun x hx => (hX_all x hx).2.1) (fun x hx => (hX_all x hx).2.2.2)
  let ρ' := min ρ ρ_inv
  have hRρ' : R < ρ' := lt_min hRρ hRρ_inv
  have hFd' : DifferentiableOn ℂ F (ball 0 ρ') := hFd.mono (ball_subset_ball (min_le_left _ _))
  have hbd' : DifferentiableOn ℂ b (ball 0 ρ') := hbd.mono (ball_subset_ball (min_le_left _ _))
  have hInv_d' : DifferentiableOn ℂ (lowerPhiInv phi c) (ball 0 ρ') :=
    hInv_d.mono (ball_subset_ball (min_le_right _ _))
  have hInv_sh' : ∀ z ∈ ball (0 : ℂ) ρ', lowerPhiInv phi c z ∈ ball (0 : ℂ) d.rAShrunk :=
    fun z hz => hInv_sh z (ball_subset_ball (min_le_right _ _) hz)
  have hfsK_c : Continuous fsK := continuous_iff_continuousAt.2 fun x => (hasDerivAt_fsK x).continuousAt
  have hfsKp_c : Continuous fsKp := by
    unfold fsKp
    have hcAi : Continuous airyAi := continuous_iff_continuousAt.2 fun x => (hasDerivAt_airyAi x).continuousAt
    have hcAi' : Continuous airyAi' := continuous_iff_continuousAt.2 fun x => (hasDerivAt_airyAi' x).continuousAt
    have hcBi : Continuous airyBi := continuous_iff_continuousAt.2 fun x => (hasDerivAt_airyBi x).continuousAt
    have hcBi' : Continuous airyBiDeriv := continuous_iff_continuousAt.2 fun x => (hasDerivAt_airyBiDeriv x).continuousAt
    exact continuous_const.mul ((continuous_const.mul hcAi').mul hcBi' |>.add
      ((continuous_const.mul continuous_id).mul hcAi |>.mul hcBi))
  have hF_re_c : ContinuousOn (fun x : ℝ => (F (x : ℂ)).re) (Icc (-R) R) :=
    Complex.continuous_re.continuousOn.comp
      (hFd'.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx => by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.2 hx).trans_lt hRρ')
      (mapsTo_univ _ _)
  have hb_re_c : ContinuousOn (fun x : ℝ => (b (x : ℂ)).re) (Icc (-R) R) :=
    Complex.continuous_re.continuousOn.comp
      (hbd'.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx => by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.2 hx).trans_lt hRρ')
      (mapsTo_univ _ _)
  have hL0_int : IntervalIntegrable (fun x : ℝ => (F (x : ℂ)).re * (b (x : ℂ)).re *
      (gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x) - fsK x)) volume (-R) R :=
    ((hF_re_c.mul hb_re_c).mul (hk0_c.sub hfsK_c.continuousOn)).intervalIntegrable_of_Icc
      (by linarith only [hR_nn])
  have hL0_saddle : ∀ x : ℝ, |x| ≤ R →
      let lam := c ^ (-(1 / 3 : ℝ))
      let R_c := d.s₁ / lam
      let R₀ := Rs d / lam
      let ax := (lowerPhiInv phi c (x : ℂ)).re
      ∀ (hR1' : 1 ≤ R_c) (hRR' : R_c < R₀) (hUR' : CtSd.kap * |d.uReal c ax| ≤ R_c ^ 2 / 16),
      |gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x) -
        fsOpCh (fsChain hR1' hRR' hUR') (d.uReal c ax)
          (fun w => d.B c ax ((lam : ℂ) * w))| ≤ C_ext0 * c ^ (-(3 / 2 : ℝ)) := by
    intro x hx lam R_c R₀ ax hR1' hRR' hUR'
    have hax_abs : |ax| < a_cut := by
      have ha_c : (ax : ℂ) = lowerPhiInv phi c (x : ℂ) := Complex.ext rfl (hInv_im x hx).symm
      have hax_eq : |ax| = ‖lowerPhiInv phi c (x : ℂ)‖ := by rw [← ha_c, Complex.norm_real, Real.norm_eq_abs]
      rw [hax_eq]
      exact (hAx_lt x hx).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hx_eq := (hX_all x hx).2.2.2
    dsimp only [xR]
    rw [← hx_eq]
    exact hSaddle0 hc_c0 hax_abs hR1' hRR' hUR'
  have hBound0 := hPair0 (n := c) (R := R) (ρ := ρ') (Bn := Bn) (MF := MF)
    (F := F) (b := b) (aInv := lowerPhiInv phi c)
    (hc0_n.trans hc_c0) hR1 hRρ' hRlo hRhi hBn hFd' hbd' hInv_d' hInv_sh'
    hFr hbr hInv_im hInv_u hb_bd hMF hL0_saddle hL0_int
  have hηF_nn : 0 ≤ ∫ θ in (0 : ℝ)..π, R * ‖F (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ) :=
    intervalIntegral.integral_nonneg Real.pi_pos.le fun θ _ =>
      div_nonneg (mul_nonneg hR_nn (norm_nonneg _)) (Real.exp_pos _).le
  have hMF_nn : 0 ≤ MF :=
    le_trans (intervalIntegral.integral_nonneg (by linarith only [hR_nn]) fun _ _ => norm_nonneg _) hMF
  have hRes0 : |∫ x in (-R)..R, (F (x : ℂ)).re * (b (x : ℂ)).re *
      (gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x) - fsK x)| ≤
      Bn * (C_eta * c⁻¹ * (∫ θ in (0 : ℝ)..π, R * ‖F (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ)) +
        (C_rem * c ^ (-(5 / 3 : ℝ)) + C_ext * c ^ (-(3 / 2 : ℝ))) * MF) := by
    refine hBound0.trans (mul_le_mul_of_nonneg_left ?_ hBn)
    gcongr
    · exact le_max_left _ _
    · exact le_max_left _ _
    · exact le_max_left _ _
  -- Part 2: `gwKedge1Eps` via `fs_aux` + `fs_pairing_coeffs`
  have hc_aux_n0 : dAux.n₀ ≤ c := hc01_n.trans hc_c01
  obtain ⟨hcK_d, hcKp_d, hcK_bd, hcKp_bd, hAux_exp⟩ := hAux c hc_aux_n0
  set cK : ℂ → ℂ := fun u => dAux.CnStar c (lowerPhiInv phi c u)
  set cJ : ℂ → ℂ := fun _ => 0
  set cKp : ℂ → ℂ := fun u => dAux.TnStar c (lowerPhiInv phi c u)
  have hcK_d' : DifferentiableOn ℂ cK (ball 0 ρ') :=
    hcK_d.comp hInv_d' fun z hz => by rw [gwHalfCubicAux_rAShrunk_eq]; exact hInv_sh' z hz
  have hcJ_d' : DifferentiableOn ℂ cJ (ball 0 ρ') := differentiableOn_const 0
  have hcKp_d' : DifferentiableOn ℂ cKp (ball 0 ρ') :=
    hcKp_d.comp hInv_d' fun z hz => by rw [gwHalfCubicAux_rAShrunk_eq]; exact hInv_sh' z hz
  have hcK_real : ∀ x : ℝ, |x| ≤ R → (cK (x : ℂ)).im = 0 := fun x hx => by
    have ha_c : (((lowerPhiInv phi c (x : ℂ)).re : ℝ) : ℂ) = lowerPhiInv phi c (x : ℂ) :=
      Complex.ext rfl (hInv_im x hx).symm
    have hax_mem : lowerPhiInv phi c (x : ℂ) ∈ ball (0 : ℂ) dAux.rAShrunk := by
      rw [gwHalfCubicAux_rAShrunk_eq]
      exact hInv_sh' _ (mem_ball_zero_iff.2 (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx.trans_lt hRρ'))
    have hax_abs : |(lowerPhiInv phi c (x : ℂ)).re| < dAux.rAShrunk := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, ha_c, ← mem_ball_zero_iff]; exact hax_mem
    dsimp [cK]
    rw [← ha_c]
    exact (hcKp_bd _ hax_abs).1
  have hcKp_real : ∀ x : ℝ, |x| ≤ R → (cKp (x : ℂ)).im = 0 := fun x hx => by
    have ha_c : (((lowerPhiInv phi c (x : ℂ)).re : ℝ) : ℂ) = lowerPhiInv phi c (x : ℂ) :=
      Complex.ext rfl (hInv_im x hx).symm
    have hax_mem : lowerPhiInv phi c (x : ℂ) ∈ ball (0 : ℂ) dAux.rAShrunk := by
      rw [gwHalfCubicAux_rAShrunk_eq]
      exact hInv_sh' _ (mem_ball_zero_iff.2 (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx.trans_lt hRρ'))
    have hax_abs : |(lowerPhiInv phi c (x : ℂ)).re| < dAux.rAShrunk := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, ha_c, ← mem_ball_zero_iff]; exact hax_mem
    dsimp [cKp]
    rw [← ha_c]
    exact (hcKp_bd _ hax_abs).2
  have hR_pos : 0 < R := by linarith only [hR1]
  have hcK_bd' : ∀ θ ∈ Icc (0 : ℝ) π, ‖cK (circleMap 0 R θ)‖ ≤ M_C1 := fun θ _ =>
    (hcK_bd _ (by
      rw [gwHalfCubicAux_rAShrunk_eq]
      exact hInv_sh' _ (mem_ball_zero_iff.2 (by simpa [abs_of_pos hR_pos] using hRρ')))).1
  have hcKp_bd' : ∀ θ ∈ Icc (0 : ℝ) π, ‖cKp (circleMap 0 R θ)‖ ≤ M_T1 := fun θ _ =>
    (hcK_bd _ (by
      rw [gwHalfCubicAux_rAShrunk_eq]
      exact hInv_sh' _ (mem_ball_zero_iff.2 (by simpa [abs_of_pos hR_pos] using hRρ')))).2
  set err1 : ℝ → ℝ := fun x => c⁻¹ * gwKedge1Eps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x) -
    (c⁻¹ * (cK (x : ℂ)).re * fsK x + c ^ (-(2 / 3 : ℝ)) * (cJ (x : ℂ)).re * fsJ x +
      c ^ (-(4 / 3 : ℝ)) * (cKp (x : ℂ)).re * fsKp x)
  have herr1_bd : ∀ x ∈ Icc (-R) R,
      |err1 x| ≤ C_rem1 * c ^ (-(5 / 3 : ℝ)) + C_ext1 * c ^ (-(5 / 2 : ℝ)) := by
    intro x hx
    have hax_abs_x : |x| ≤ R := abs_le.2 hx
    set ax := (lowerPhiInv phi c (x : ℂ)).re
    have hax_lt1 : |ax| < a_cut1 := by
      have ha_c : (ax : ℂ) = lowerPhiInv phi c (x : ℂ) := Complex.ext rfl (hInv_im x hax_abs_x).symm
      have hax_eq : |ax| = ‖lowerPhiInv phi c (x : ℂ)‖ := by rw [← ha_c, Complex.norm_real, Real.norm_eq_abs]
      rw [hax_eq]
      exact (hAx_lt x hax_abs_x).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hax_sh : (ax : ℂ) ∈ ball (0 : ℂ) dAux.rAShrunk := by
      have ha_c : (ax : ℂ) = lowerPhiInv phi c (x : ℂ) := Complex.ext rfl (hInv_im x hax_abs_x).symm
      rw [ha_c, gwHalfCubicAux_rAShrunk_eq]
      exact hInv_sh' _ (mem_ball_zero_iff.2 (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hax_abs_x.trans_lt hRρ'))
    have hu_aux : dAux.uReal c ax = x := by
      rw [gwHalfCubicAux_uReal_eq]; exact hInv_u x hax_abs_x
    have hcs1_aux : dAux.s₁ ^ (-3 : ℝ) < c := by
      rw [show dAux.s₁ = d.s₁ from gwHalfCubicAux_s₁_eq prob prob.hw]
      dsimp [c_s₁] at hc_s1; linarith only [hc_s1]
    have hR_kap_aux : R ≤ (dAux.s₁ ^ 2 / (16 * CtSd.kap)) * c ^ (2 / 3 : ℝ) := by
      rw [show dAux.s₁ = d.s₁ from gwHalfCubicAux_s₁_eq prob prob.hw]; exact hR_le_kap
    obtain ⟨hR1_a, hRR_a, hUR_a⟩ := gw_chain_conds_of_radius dAux.hs₁ hc_pos hcs1_aux hR_kap_aux hax_abs_x
    have hUR_u : CtSd.kap * |dAux.uReal c ax| ≤ (dAux.s₁ / c ^ (-(1 / 3 : ℝ))) ^ 2 / 16 := by
      rw [hu_aux]; exact hUR_a
    have hsad1 := hSaddle1 hc_c01 hax_lt1 hR1_a hRR_a hUR_u
    rw [(hX_all x hax_abs_x).2.2.2] at hsad1
    have ha_c : (ax : ℂ) = lowerPhiInv phi c (x : ℂ) := Complex.ext rfl (hInv_im x hax_abs_x).symm
    have haux_b := hAux_exp ax (by simpa [Complex.norm_real, Real.norm_eq_abs, mem_ball_zero_iff] using hax_sh)
      hR1_a hRR_a hUR_u
    set u' : ℝ := dAux.uReal c ax
    set Lop := fsOpCh (fsChain hR1_a hRR_a hUR_u) u'
      (fun w => dAux.B c ax (((c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * w))
    have hsplit_e : err1 x =
        c⁻¹ * (gwKedge1Eps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x) - Lop) +
        (c⁻¹ * Lop - (c⁻¹ * (cK (x : ℂ)).re * fsK u' + c ^ (-(4 / 3 : ℝ)) * (cKp (x : ℂ)).re * fsKp u')) := by
      have hfsK_eq : fsK u' = fsK x := congrArg fsK hu_aux
      have hfsKp_eq : fsKp u' = fsKp x := congrArg fsKp hu_aux
      dsimp [err1, cK, cJ, cKp]
      rw [← ha_c, hfsK_eq, hfsKp_eq]
      simp only [mul_zero, zero_mul, add_zero]
      ring
    have h1 : |c⁻¹ * (gwKedge1Eps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x) - Lop)| ≤
        C_ext1 * c ^ (-(5 / 2 : ℝ)) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hc_pos)]
      have hpow52 : c⁻¹ * c ^ (-(3 / 2 : ℝ)) = c ^ (-(5 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one c, ← Real.rpow_add hc_pos]; norm_num
      calc c⁻¹ * |gwKedge1Eps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x) - Lop|
          ≤ c⁻¹ * (C_ext1 * c ^ (-(3 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hsad1 (inv_pos.mpr hc_pos).le
        _ = C_ext1 * c ^ (-(5 / 2 : ℝ)) := by rw [← mul_assoc, mul_comm c⁻¹ C_ext1, mul_assoc, hpow52]
    have h2 : |c⁻¹ * Lop - (c⁻¹ * (cK (x : ℂ)).re * fsK u' + c ^ (-(4 / 3 : ℝ)) * (cKp (x : ℂ)).re * fsKp u')| ≤
        C_rem1 * c ^ (-(5 / 3 : ℝ)) := by
      have hsub_eq : c⁻¹ * Lop - (c⁻¹ * (cK (x : ℂ)).re * fsK u' + c ^ (-(4 / 3 : ℝ)) * (cKp (x : ℂ)).re * fsKp u') =
          c⁻¹ * (Lop - ((dAux.CnStar c (ax : ℂ)).re * fsK u' +
            c ^ (-(1 / 3 : ℝ)) * (dAux.TnStar c (ax : ℂ)).re * fsKp u')) := by
        dsimp [cK, cKp]
        rw [← ha_c]
        have hpow43 : c⁻¹ * c ^ (-(1 / 3 : ℝ)) = c ^ (-(4 / 3 : ℝ)) := by
          rw [← Real.rpow_neg_one c, ← Real.rpow_add hc_pos]; norm_num
        calc c⁻¹ * Lop - (c⁻¹ * (dAux.CnStar c (ax : ℂ)).re * fsK u' +
              c ^ (-(4 / 3 : ℝ)) * (dAux.TnStar c (ax : ℂ)).re * fsKp u')
            = c⁻¹ * Lop - (c⁻¹ * (dAux.CnStar c (ax : ℂ)).re * fsK u' +
                (c⁻¹ * c ^ (-(1 / 3 : ℝ))) * (dAux.TnStar c (ax : ℂ)).re * fsKp u') := by
              rw [hpow43]
          _ = _ := by ring
      have hpow53 : c⁻¹ * c ^ (-(2 / 3 : ℝ)) = c ^ (-(5 / 3 : ℝ)) := by
        rw [← Real.rpow_neg_one c, ← Real.rpow_add hc_pos]; norm_num
      rw [hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr hc_pos)]
      calc c⁻¹ * |Lop - ((dAux.CnStar c (ax : ℂ)).re * fsK u' +
              c ^ (-(1 / 3 : ℝ)) * (dAux.TnStar c (ax : ℂ)).re * fsKp u')|
          ≤ c⁻¹ * (C_rem1 * c ^ (-(2 / 3 : ℝ))) := mul_le_mul_of_nonneg_left haux_b (inv_pos.mpr hc_pos).le
        _ = C_rem1 * c ^ (-(5 / 3 : ℝ)) := by rw [← mul_assoc, mul_comm c⁻¹ C_rem1, mul_assoc, hpow53]
    rw [hsplit_e]
    exact (abs_add_le _ _).trans (by linarith only [h1, h2])
  have hcK_re_c : ContinuousOn (fun x : ℝ => (cK (x : ℂ)).re) (Icc (-R) R) :=
    Complex.continuous_re.continuousOn.comp
      (hcK_d'.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx => by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.2 hx).trans_lt hRρ')
      (mapsTo_univ _ _)
  have hcKp_re_c : ContinuousOn (fun x : ℝ => (cKp (x : ℂ)).re) (Icc (-R) R) :=
    Complex.continuous_re.continuousOn.comp
      (hcKp_d'.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx => by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.2 hx).trans_lt hRρ')
      (mapsTo_univ _ _)
  have herr1_int : IntervalIntegrable (fun x : ℝ => (F (x : ℂ)).re * (b (x : ℂ)).re * err1 x) volume (-R) R := by
    have hsum_c : ContinuousOn (fun x : ℝ => c⁻¹ * (cK (x : ℂ)).re * fsK x +
        c ^ (-(2 / 3 : ℝ)) * (cJ (x : ℂ)).re * fsJ x +
        c ^ (-(4 / 3 : ℝ)) * (cKp (x : ℂ)).re * fsKp x) (Icc (-R) R) := by
      have hcJ_re_c : ContinuousOn (fun x : ℝ => (cJ (x : ℂ)).re) (Icc (-R) R) := continuousOn_const
      have hfsJ_c : Continuous fsJ :=
        (continuous_iff_continuousAt.2 fun x => (hasDerivAt_airyAi x).continuousAt).mul
          (continuous_iff_continuousAt.2 fun x => (hasDerivAt_airyBi x).continuousAt)
      exact (((continuousOn_const.mul hcK_re_c).mul hfsK_c.continuousOn).add
        ((continuousOn_const.mul hcJ_re_c).mul hfsJ_c.continuousOn)).add
        ((continuousOn_const.mul hcKp_re_c).mul hfsKp_c.continuousOn)
    exact ((hF_re_c.mul hb_re_c).mul ((continuousOn_const.mul hk1_c).sub hsum_c)).intervalIntegrable_of_Icc
      (by linarith only [hR_nn])
  have hBound1 := fs_pairing_coeffs hc_1 hR1 hRρ' hcl hRlo hRhi hBn (by norm_num : (0 : ℝ) ≤ 0) hMC1 hMT1
    (by positivity) hFd' hbd' hcJ_d' hcK_d' hcKp_d' hFr hbr (fun _ _ => rfl) hcK_real hcKp_real
    hb_bd (fun _ _ => by simp [cJ]) hcK_bd' hcKp_bd' hMF herr1_bd herr1_int
  have hcongr1 : ∫ x in (-R)..R, (F (x : ℂ)).re * (b (x : ℂ)).re *
      (c⁻¹ * gwKedge1Eps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x)) =
      ∫ x in (-R)..R, (F (x : ℂ)).re * (b (x : ℂ)).re *
        (c⁻¹ * (cK (x : ℂ)).re * fsK x + c ^ (-(2 / 3 : ℝ)) * (cJ (x : ℂ)).re * fsJ x +
          c ^ (-(4 / 3 : ℝ)) * (cKp (x : ℂ)).re * fsKp x + err1 x) :=
    intervalIntegral.integral_congr fun x _ => by dsimp [err1]; ring
  have hBound1' : |∫ x in (-R)..R, (F (x : ℂ)).re * (b (x : ℂ)).re *
      (c⁻¹ * (cK (x : ℂ)).re * fsK x + c ^ (-(2 / 3 : ℝ)) * (cJ (x : ℂ)).re * fsJ x +
        c ^ (-(4 / 3 : ℝ)) * (cKp (x : ℂ)).re * fsKp x + err1 x)| ≤
      Bn * (C_eta1 * c⁻¹ * (∫ θ in (0 : ℝ)..π, R * ‖F (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ)) +
        (C_rem1 * c ^ (-(5 / 3 : ℝ)) + C_ext1 * c ^ (-(5 / 2 : ℝ))) * MF) := by
    refine hBound1.trans_eq ?_
    dsimp [C_eta1]
    simp only [mul_zero, add_zero]
  have hRes1 : |∫ x in (-R)..R, (F (x : ℂ)).re * (b (x : ℂ)).re *
      (c⁻¹ * gwKedge1Eps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x))| ≤
      Bn * (C_eta * c⁻¹ * (∫ θ in (0 : ℝ)..π, R * ‖F (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ)) +
        (C_rem * c ^ (-(5 / 3 : ℝ)) + C_ext * c ^ (-(5 / 2 : ℝ))) * MF) := by
    rw [hcongr1]
    refine hBound1'.trans (mul_le_mul_of_nonneg_left ?_ hBn)
    gcongr
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact le_max_right _ _
  exact ⟨hRes0, hRes1⟩

end

end FormalResearch.ModularBootstrap.FiveTerm

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.gw_kedge1_saddle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.gw_kedge1_saddle

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.gwHalfCubic_uReal_lowerPhiInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.gwHalfCubic_uReal_lowerPhiInv

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.gw_kedge_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.gw_kedge_signed
