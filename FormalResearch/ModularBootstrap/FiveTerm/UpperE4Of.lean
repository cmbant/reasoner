module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Cpre
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Point
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Links
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Prelim
public import FormalResearch.ModularBootstrap.FiveTerm.UpperTauWindow
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpHankel
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBCWindow

/-!
# `E4` from `E0, E1, E2, E0ii'` and the tip link (`cts:regI-vdC`, Lemma C11 (2))

`e4_of` assembles every clause of `E4`.  Over the `UniformEst` shell it combines

* `upperE4_cpre` (all non-`Ẽ` clauses, the explicit amplitude data `(F, ψt)` with `F` the comb remainder of `E2`, the Hankel identity of
  `-ĥ_0 e^{c'L}` for this `F`),
* `upperIbp_s5` (the three-piece decomposition of the edge integral, the line and saddle bounds for the segment remainder, the bound for `E`),
* `e4_links` (the `C_pre`, `C^up_sub`, `B_1` links at the Hankel parameter `k_x = 4π c x/3`),
* `upperB1_precision_generic` (`B_1 ∈ C¹`, `|B_1| + |B_1'| ≤ C c^{-2/3}`),
* `tau_window` (`σ_δ(a(x)) ≍ δ`), the tip chart, `etilde_E4_point` (both `Ẽ` clauses).

The extra hypothesis `TipLink` is the analytic continuation of the tip link `a(x) = -K τ(x)` (`K = 2^{2/3} β_tip`, `τ = langerTau`) through the
turning point: for `x ≥ ξ_*` it is `upperTip_chart`; for `x < ξ_*` it is needed to identify the Airy argument `v = κ_comb σ̂(x)` of `E4` with
`-(c^{2/3} â)/2^{2/3}` (`vhat_eq`).
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.ModularBootstrap.Upper.Comb

noncomputable section

/-- **The tip link through the turning point.**  Near `ξ_*`, `a(x) = -K τ(x)`, `K = 2^{2/3} β_tip`, `τ = langerTau` (both are real-analytic in `x`
and agree for `x ≥ ξ_*`: `upperTip_chart`). -/
def TipLink : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, |x - xiStar| < r → aOfX x = -((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip) * langerTau x

/-- **`E4`.**  Class: proved from `E0, E1, E2, E0ii'` and `TipLink`. -/
theorem e4_of (hT : TipLink) (h0 : E0) (h1 : E1) (h2 : E2) (h0' : E0ii') : E4 := by
  obtain ⟨rc, Ψ, α, hrc, hΨ0, hα, Hcpre⟩ := upperE4_cpre h0 h1 h2
  obtain ⟨rT, hrT, hTL⟩ := hT
  obtain ⟨rbar5, hrbar5, H5⟩ := upperIbp_s5 1 Ψ
  obtain ⟨r₀L, hr₀L, HL⟩ := e4_links h0 h0'
  obtain ⟨r₀B, hr₀B, HB⟩ := upperB1_precision_generic h0 h0'
  obtain ⟨rτ, δτ, Cτ, hrτ, hδτ, hCτ1, Hτ⟩ := tau_window
  obtain ⟨rt, κt, a₁t, hrt, hκt, ha₁t, Hchart⟩ := upperTip_chart
  obtain ⟨-, τ0, CE0, hτ0, hCE0, hE0⟩ := h0
  have hβ := betaTip_pos
  have hKpos : 0 < (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip := by positivity
  have hξ := xiStar_pos
  -- the common radius
  set rS : ℝ := min (min (min rc rbar5) (min r₀L r₀B)) (psiKtip * τ0) with hrSdef
  have hψK : 0 < psiKtip * τ0 := by unfold psiKtip; positivity
  have hrS : 0 < rS := lt_min (lt_min (lt_min hrc hrbar5) (lt_min hr₀L hr₀B)) hψK
  have hrS_c : rS ≤ rc := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hrS_5 : rS ≤ rbar5 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hrS_L : rS ≤ r₀L := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hrS_B : rS ≤ r₀B := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hrS_K : rS ≤ psiKtip * τ0 := min_le_right _ _
  -- the cutoff `s₁`
  set s₁ : ℝ := min 1 (rS / 5) with hs₁def
  have hs₁ : 0 < s₁ := lt_min one_pos (by positivity)
  have hs₁1 : s₁ ≤ 1 := min_le_left _ _
  have hs₁r : s₁ ≤ rS / 5 := min_le_right _ _
  have hs20 : 20 * s₁ ^ 2 ≤ rS ^ 2 := by nlinarith only [hs₁r, hs₁, hrS]
  obtain ⟨η₅, δ₅, hη₅, hδ₅, H5a⟩ := H5 rS hrS hrS_5
  obtain ⟨CR, CE5, c5, CK, CV, CS, hCR, hCE5, hc5, hCK, hCV, hCS, H5b⟩ := H5a s₁ hs₁ hs₁1 hs20
  obtain ⟨CL, Ck, Rk, rwL, δL, hCL, hCk, hRk, hrwL, hδL, HLa⟩ := HL rS hrS hrS_L
  obtain ⟨CB, δB, hCB, hδB, HBa⟩ := HB rS hrS hrS_B
  -- smallness of the chart
  set A : ℝ := min (s₁ ^ 2 / 4) (gammaRad rS / 4) with hAdef
  have hgr : 0 < gammaRad rS := gammaRad_pos hrS
  have hA : 0 < A := lt_min (by positivity) (by positivity)
  have hA1 : A ≤ s₁ ^ 2 / 4 := min_le_left _ _
  have hA2 : A ≤ gammaRad rS / 4 := min_le_right _ _
  obtain ⟨rwA, hrwA, HA⟩ := aOfX_abs_lt A hA
  set ρ : ℝ := min (min (min rT rτ) (min rt rwL)) (min rwA (xiStar / 2)) with hρdef
  have hρ : 0 < ρ := lt_min (lt_min (lt_min hrT hrτ) (lt_min hrt hrwL)) (lt_min hrwA (by positivity))
  have hρT : ρ ≤ rT := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hρτ : ρ ≤ rτ := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hρt : ρ ≤ rt := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρL : ρ ≤ rwL := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hρA : ρ ≤ rwA := (min_le_right _ _).trans (min_le_left _ _)
  have hρξ : ρ ≤ xiStar / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set δall : ℝ := min (min (min δ₅ δL) (min δB δτ)) (1 / 40) with hδalldef
  have hδall : 0 < δall := lt_min (lt_min (lt_min hδ₅ hδL) (lt_min hδB hδτ)) (by norm_num)
  have hδ₅' : δall ≤ δ₅ := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδL' : δall ≤ δL := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδB' : δall ≤ δB := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδτ' : δall ≤ δτ := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hδ40 : δall ≤ 1 / 40 := min_le_right _ _
  -- the shell
  obtain ⟨r0, hr0, H1⟩ := Hcpre ρ hρ
  refine ⟨r0, hr0, fun rs hrs hrsr => ?_⟩
  obtain ⟨R, hR, H2⟩ := H1 rs hrs hrsr
  refine ⟨R, hR, fun P0 hP0 => ?_⟩
  obtain ⟨Ccp, hCcp, H3⟩ := H2 P0 hP0
  have hCcp0 : 0 < Ccp := by linarith only [hCcp]
  -- constants
  set x₀ : ℝ := xiStar / 2 with hx₀def
  have hx₀ : 0 < x₀ := by positivity
  set Cx : ℝ := 2 * Real.sqrt (2 * π / (3 * x₀)) with hCxdef
  have hCx : 0 ≤ Cx := by positivity
  set Ee : ℝ := Real.exp (1 + Ψ * Rk) with hEedef
  set kc : ℝ := 3 / (4 * π * x₀) + 1 with hkcdef
  have hkc : 0 < kc := by positivity
  set kp : ℝ := kTip ^ (-(2 / 3) : ℝ) with hkpdef
  have hkp : 0 < kp := Real.rpow_pos_of_pos kTip_pos _
  have hEe : 0 < Ee := Real.exp_pos _
  set CP : ℝ := Cx * (Ck * Ee * kc) with hCPdef
  set CSk : ℝ := Cx * (3 * (Ck * Ee * kc) / rS ^ 2) with hCSkdef
  set CSfull : ℝ := CL * (1 + Ccp ^ 2 * kp ^ 2 + Ψ) + CSk with hCSfulldef
  set CBk : ℝ := 2 * (Ck * Ee * kc) / rS with hCBkdef
  set Cd : ℝ := 3 * P0.Kδ with hCddef
  set Cm : ℝ := Ccp * kp with hCmdef
  set CBfull : ℝ := CB * (1 + Cd + Cm + Ψ) with hCBfulldef
  have hKδ := P0.Kδ_pos
  set C₁ : ℝ := max (max 1 P0.Kδ) (max (max CP CSfull) (max CBk CBfull)) with hC₁def
  have hC₁1 : 1 ≤ C₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hC₁K : P0.Kδ ≤ C₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hC₁P : CP ≤ C₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hC₁S : CSfull ≤ C₁ := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hC₁Bk : CBk ≤ C₁ := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC₁Bf : CBfull ≤ C₁ := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨KE, Cg, hKE, hCg, HE⟩ := etilde_E4_point C₁ Cx hC₁1 hCx hs₁ hs₁1 hx₀ hCK hCV hCS hCR hCE5 hc5
  have hCBfull0 : 0 ≤ CBfull := by positivity
  set Cfin : ℝ := 1 + Ccp + CBfull + KE + Cg with hCfindef
  have hCfin1 : 1 ≤ Cfin := by linarith only [hCcp0, hCBfull0, hKE, hCg]
  refine ⟨Cfin, hCfin1, fun P hP hPR D hD => ?_⟩
  subst hP
  obtain ⟨c0, H4⟩ := H3 P rfl hPR D hD
  obtain ⟨c1, hc1th⟩ := eventually_atTop.mp
    (e4_thresholds P.toCutoffParams (Ccp := Ccp) (Ψ := Ψ) hs₁ hrS hδall hη₅ (zero_le_one.trans hCτ1))
  refine ⟨max c0 c1, fun c hc d hd => ?_⟩
  have hcc0 : c0 ≤ c := (le_max_left _ _).trans hc
  have hcc1 : c1 ≤ c := (le_max_right _ _).trans hc
  obtain ⟨hc1', hδpos, hδ10, Cpre, F, ψt, hCpre, hAmp, hFdN, hFbN, hBD, hHank, hwin⟩ := H4 c hcc0 d hd
  obtain ⟨hFd, hFb, hFh, hF0, hFre, hψd, hψb, hψα, hψ0⟩ := hAmp
  obtain ⟨hcexp, hδa, hηδ, hΨ1, hΨ2, hM1, hτ1, hσ2⟩ := hc1th c hcc1
  set P0 : CutoffParams := P.toCutoffParams with hP0def
  set δ : ℝ := delta P0 c with hδdef
  have hc0 : 0 < c := by linarith only [hc1']
  have hc1c : 1 ≤ c := hc1'.le
  have hlam0 : 0 ≤ lam c := by
    unfold lam lambdaComb; exact Real.rpow_nonneg (by have := kTip_pos; positivity) _
  have hδ5 : δ < δ₅ := hδa.trans_le hδ₅'
  have hδL1 : δ < δL := hδa.trans_le hδL'
  have hδB1 : δ < δB := hδa.trans_le hδB'
  have hδτ1 : δ < δτ := hδa.trans_le hδτ'
  have hδ40' : δ < 1 / 40 := hδa.trans_le hδ40
  have hδ4 : δ < 1 / 4 := by linarith only [hδ40']
  -- restricted phase
  have hψd' : DifferentiableOn ℂ ψt (ball (0 : ℂ) rS) := hψd.mono (ball_subset_ball hrS_c)
  have hψb' : ∀ a' ∈ ball (0 : ℂ) rS, ‖ψt a'‖ ≤ Ψ := fun a' ha' => hψb a' (ball_subset_ball hrS_c ha')
  have hFb1 : ∀ b : ℂ, |b.im - 1 / 2| < 1 / 16 → ‖F b‖ ≤ 1 := fun b hb => (hFbN b hb).trans hM1
  have hM0 : 0 ≤ Ccp * lam c := mul_nonneg hCcp0.le hlam0
  -- `B_1`
  have hδCd : δ ≤ Cd * c ^ (-(2 / 3) : ℝ) := delta_le_rpow P0 hc1c
  have hMCm : Ccp * lam c ≤ Cm * c ^ (-(2 / 3) : ℝ) := by
    rw [lam_eq_rpow hc0]; rw [hCmdef, hkpdef]; ring_nf; exact le_refl _
  have hAg : A < gammaRad rS / 2 := by linarith only [hA2, hgr]
  obtain ⟨B1, hB1c, hB1eq, hB1bd⟩ := HBa δ hδpos hδB1 c (Ccp * lam c) Ψ α Cd Cm F ψt hc1c hM0 hM1
    (by positivity) (by positivity) hα hδCd hMCm hΨ2 hFd hFb hψd' hψb' hψα A hA.le hAg
  refine ⟨Cpre, B1, hCpre, hB1c, fun x hx1 hx2 => ?_⟩
  obtain ⟨hxρ, hEq, hpos, hder, hclose, hband⟩ := hwin x hx1 hx2
  have hxT : |x - xiStar| < rT := hxρ.trans_le hρT
  have hxτ : |x - xiStar| < rτ := hxρ.trans_le hρτ
  have hxt : |x - xiStar| < rt := hxρ.trans_le hρt
  have hxL : |x - xiStar| < rwL := hxρ.trans_le hρL
  have hxA : |x - xiStar| < rwA := hxρ.trans_le hρA
  have hxξ : |x - xiStar| < xiStar / 2 := hxρ.trans_le hρξ
  have hxx₀ : x₀ ≤ x := by
    have := (abs_lt.mp hxξ).1
    rw [hx₀def]; linarith only [this]
  have hx0 : 0 < x := lt_of_lt_of_le hx₀ hxx₀
  set a : ℝ := aOfX x with ha
  have haA : |a| < A := HA x hxA
  have hax : |a| ≤ s₁ ^ 2 / 4 := haA.le.trans hA1
  have haS : |a| < rS := by
    have h1 : s₁ ^ 2 / 4 ≤ s₁ / 4 := by nlinarith only [hs₁, hs₁1]
    linarith only [haA, hA1, h1, hs₁r, hrS]
  obtain ⟨-, -, hxp, -, -, -, -⟩ := Hchart x hxt
  have hxre : (virXPrime (a : ℂ)).re = x := by
    have : virXPrime ((a : ℝ) : ℂ) = (x : ℂ) := hxp
    rw [this]; simp
  -- the phase
  obtain ⟨⟨Ψc, hΨcd, hΨcr, hΨcb, -⟩, -⟩ := hE0 δ hδpos hδ4
  have heq := eq_psiTilde_of_agree (δ := δ) (CΨ := CE0) hrS hrS_K hα hΨcd hΨcb hΨcr hψd' hψα
  set K : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip with hKdef
  have hKpsi : psiKtip = K := rfl
  set ψ : ℝ := -K * psiDelta δ (-a / K) with hψdef
  have haτ : |-a / K| < τ0 := by
    rw [abs_div, abs_neg, abs_of_pos hKpos, div_lt_iff₀ hKpos]
    have : |a| < psiKtip * τ0 := haS.trans_le hrS_K
    rw [hKpsi] at this
    linarith only [this]
  have hψa : ψt (a : ℂ) = (ψ : ℂ) := by
    rw [heq (a : ℂ) (mem_ball_zero_iff.mpr (by rwa [Complex.norm_real, Real.norm_eq_abs]))]
    unfold psiTilde
    rw [hKpsi]
    have h1 : -(a : ℂ) / (K : ℂ) = ((-a / K : ℝ) : ℂ) := by push_cast; ring
    rw [h1, hΨcr _ haτ]
    rw [hψdef]; push_cast; ring
  have hlink : a = -K * langerTau x := hTL x hxT
  have hv : kappaComb * sigmaHat P0 c x = -(c ^ (2 / 3 : ℝ) * (a + ψ / c)) / (2 : ℝ) ^ (2 / 3 : ℝ) :=
    vhat_eq hc0 hlink hψdef
  -- `σ`
  obtain ⟨⟨hσlo, hσhi⟩, -⟩ := Hτ 0 δ x hδpos hδτ1 hxτ
  set σ : ℝ := sigmaDelta δ a with hσdef
  have hσ0 : 0 < σ := lt_of_lt_of_le (div_pos hδpos (by linarith only [hCτ1])) hσlo
  have hτ0 : 0 < c ^ (1 / 3 : ℝ) * σ := by positivity
  have hτ1' : c ^ (1 / 3 : ℝ) * σ < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hσhi (by positivity)) hτ1
  have hσ2' : ‖-((σ : ℝ) : ℂ) ^ 2‖ ≤ rS ^ 2 / 8 := by
    rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hσ0.le]
    calc σ ^ 2 ≤ (Cτ * δ) ^ 2 := pow_le_pow_left₀ hσ0.le hσhi 2
      _ ≤ rS ^ 2 / 8 := hσ2
  -- the Hankel identity and S5
  set k : ℝ := 4 * π * c * x / 3 with hkdef
  have hk : 0 < k := by positivity
  have hHank' := upperIbp_hHank (M := 1) (s₁ := s₁) hδpos (by linarith only [hδ40']) hk hFdN hFb1 hxre (hHank x hx0)
  obtain ⟨E, hEeq, hEb, hline, hsad⟩ := H5b δ k c a ψ F ψt hδpos hδ5 hηδ hk hc1c hax hΨ1 hFdN hFb1 hψd' hψb' hψa
  have hψabs : |ψ| ≤ Ψ := by
    have := hψb' (a : ℂ) (mem_ball_zero_iff.mpr (by rwa [Complex.norm_real, Real.norm_eq_abs]))
    rwa [hψa, Complex.norm_real, Real.norm_eq_abs] at this
  have hψc : |ψ| / c ≤ s₁ ^ 2 / 4 := by
    rw [div_le_iff₀ hc0]; nlinarith only [hψabs, hΨ1]
  have hah : ‖ahat a ψ c‖ ≤ s₁ ^ 2 / 2 := by
    unfold ahat
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hc0]
    linarith only [hax, hψc]
  have hah8 : ‖-ahat a ψ c‖ ≤ rS ^ 2 / 8 := by rw [norm_neg]; nlinarith only [hah, hs20]
  have hahs : a + ψ / c ≤ s₁ ^ 2 / 2 := by
    have h1 := le_abs_self (a + ψ / c)
    have h2 : |a + ψ / c| ≤ s₁ ^ 2 / 2 := by
      have e : (((a + ψ / c : ℝ)) : ℂ) = ahat a ψ c := by unfold ahat; push_cast; ring
      have := hah
      rw [← e, Complex.norm_real, Real.norm_eq_abs] at this
      exact this
    linarith only [h1, h2]
  have hah' : -(s₁ ^ 2 / 2) ≤ a := by linarith only [neg_abs_le a, hax, sq_nonneg s₁]
  obtain ⟨hPk, hSk, hBk⟩ := HLa δ hδpos hδL1 c (Ccp * lam c) Ψ α F ψt hc1c hM0 hM1 hα hΨ2 hFd hFb hFh hFre hψd' hψb' hψα x
    hxL ψ k hk hψa haS hah8 hσ2'
  -- the three links in the form of `etilde_E4_point`
  have hCpx : Cpre x = cpreExp δ c c F ψt x := hEq.eq_of_nhds
  have hOx : 2 * Real.sqrt (2 * π / (3 * x)) ≤ Cx := sqrt_two_pi_le hx₀ hxx₀
  have hOx' : 2 * Real.sqrt (2 / (3 * x)) ≤ Cx := (sqrt_two_div_le hx0).trans hOx
  have hKA : Ck * Real.exp (Ccp * lam c + Ψ * Rk) * (1 / k + 1 / c) ≤ Ck * Ee * kc * c⁻¹ := klink_arith (x₀ := x₀) (x := x) (c := c) (Ck := Ck) (M := Ccp * lam c) (Ψ := Ψ) (R := Rk) hx₀ hxx₀ hc0
    hCk.le hM1
  have hKA0 : 0 ≤ Ck * Real.exp (Ccp * lam c + Ψ * Rk) * (1 / k + 1 / c) := by positivity
  have hP : |2 * Real.sqrt (2 / (3 * x)) * (secC0 (ampBa δ k F ψt a) (ahat a ψ c)).re - Cpre x| ≤ C₁ * c⁻¹ := by
    rw [hCpx]
    refine hPk.trans ?_
    calc 2 * Real.sqrt (2 / (3 * x)) * (Ck * Real.exp (Ccp * lam c + Ψ * Rk) * (1 / k + 1 / c)) ≤
          Cx * (Ck * Ee * kc * c⁻¹) := mul_le_mul hOx' hKA hKA0 hCx
      _ = CP * c⁻¹ := by rw [hCPdef]; ring
      _ ≤ C₁ * c⁻¹ := mul_le_mul_of_nonneg_right hC₁P (by positivity)
  have hS : |-2 * Real.sqrt (2 * π / (3 * x)) *
        (secC1 (ampBa δ k F ψt a) rS (ahat a ψ c) (σ : ℂ)).re - CsubUp x| ≤ C₁ * (δ + c⁻¹) := by
    refine hSk.trans ?_
    have hM2 : (Ccp * lam c) ^ 2 ≤ Ccp ^ 2 * kp ^ 2 * c⁻¹ := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (lam_sq_le hc1c) (sq_nonneg _)
    have hci : 0 ≤ c⁻¹ := by positivity
    have hT : 2 * Real.sqrt (2 * π / (3 * x)) *
        (3 * (Ck * Real.exp (Ccp * lam c + Ψ * Rk) * (1 / k + 1 / c)) / rS ^ 2) ≤ CSk * c⁻¹ := by
      have h3 : 3 * (Ck * Real.exp (Ccp * lam c + Ψ * Rk) * (1 / k + 1 / c)) / rS ^ 2 ≤
          3 * (Ck * Ee * kc * c⁻¹) / rS ^ 2 :=
        div_le_div_of_nonneg_right (by linarith only [hKA]) (by positivity)
      calc 2 * Real.sqrt (2 * π / (3 * x)) * (3 * (Ck * Real.exp (Ccp * lam c + Ψ * Rk) * (1 / k + 1 / c)) / rS ^ 2) ≤
            Cx * (3 * (Ck * Ee * kc * c⁻¹) / rS ^ 2) := mul_le_mul hOx h3 (by positivity) hCx
        _ = CSk * c⁻¹ := by rw [hCSkdef]; ring
    have hΨc : Ψ / c = c⁻¹ * Ψ := by rw [div_eq_inv_mul]
    have h1 : CL * (δ + 1 / c + (Ccp * lam c) ^ 2 + Ψ / c) ≤
        CL * (δ + c⁻¹ * (1 + Ccp ^ 2 * kp ^ 2 + Ψ)) := by
      refine mul_le_mul_of_nonneg_left ?_ hCL.le
      rw [one_div, hΨc]
      nlinarith only [hM2]
    have hSS : 1 ≤ 1 + Ccp ^ 2 * kp ^ 2 + Ψ := by
      have : 0 ≤ Ccp ^ 2 * kp ^ 2 := by positivity
      linarith only [this, hΨ0]
    have hCSk0 : 0 ≤ CSk := by positivity
    have hfin : CL * (δ + c⁻¹ * (1 + Ccp ^ 2 * kp ^ 2 + Ψ)) + CSk * c⁻¹ ≤ CSfull * (δ + c⁻¹) := by
      have e : CSfull * (δ + c⁻¹) - (CL * (δ + c⁻¹ * (1 + Ccp ^ 2 * kp ^ 2 + Ψ)) + CSk * c⁻¹) =
          CL * (1 + Ccp ^ 2 * kp ^ 2 + Ψ - 1) * δ + CSk * δ := by rw [hCSfulldef]; ring
      have : 0 ≤ CL * (1 + Ccp ^ 2 * kp ^ 2 + Ψ - 1) * δ + CSk * δ := by
        have : 0 ≤ 1 + Ccp ^ 2 * kp ^ 2 + Ψ - 1 := by linarith only [hSS]
        positivity
      linarith only [e, this]
    calc CL * (δ + 1 / c + (Ccp * lam c) ^ 2 + Ψ / c) +
          2 * Real.sqrt (2 * π / (3 * x)) *
            (3 * (Ck * Real.exp (Ccp * lam c + Ψ * Rk) * (1 / k + 1 / c)) / rS ^ 2) ≤
          CL * (δ + c⁻¹ * (1 + Ccp ^ 2 * kp ^ 2 + Ψ)) + CSk * c⁻¹ := add_le_add h1 hT
      _ ≤ CSfull * (δ + c⁻¹) := hfin
      _ ≤ C₁ * (δ + c⁻¹) := mul_le_mul_of_nonneg_right hC₁S (by positivity)
  have hB1a : B1 a = b1Exp δ c c F ψt a :=
    (hB1eq a ⟨(abs_lt.mp haA).1.le, (abs_lt.mp haA).2.le⟩).eq_of_nhds
  have hBd : |B1 a - (secB1 (ampBa δ k F ψt a) (ahat a ψ c)).re| ≤ C₁ * c⁻¹ := by
    rw [hB1a, abs_sub_comm]
    refine hBk.trans ?_
    calc 2 * (Ck * Real.exp (Ccp * lam c + Ψ * Rk) * (1 / k + 1 / c)) / rS ≤ 2 * (Ck * Ee * kc * c⁻¹) / rS :=
          div_le_div_of_nonneg_right (by linarith only [hKA]) hrS.le
      _ = CBk * c⁻¹ := by rw [hCBkdef]; ring
      _ ≤ C₁ * c⁻¹ := mul_le_mul_of_nonneg_right hC₁Bk (by positivity)
  obtain hB1d := hB1bd a ⟨(abs_lt.mp haA).1.le, (abs_lt.mp haA).2.le⟩
  have hp23 : 0 ≤ c ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
  have hB1b : |B1 a| ≤ C₁ * c ^ (-(2 / 3) : ℝ) :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hB1d.trans (mul_le_mul_of_nonneg_right hC₁Bf hp23))
  have hδle : δ ≤ C₁ * c⁻¹ * Real.log c := by
    have e : δ = P0.Kδ * c⁻¹ * Real.log c := by
      rw [hδdef]; unfold delta; rw [Real.rpow_neg_one]
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁K (by positivity)) (Real.log_nonneg hc1c)
  have HEx := HE (δ := δ) (k := k) (c := c) (a := a) (ψ := ψ) (rs := rS) (x := x) (Cpre := Cpre x) (Csub := CsubUp x)
    (B1 := B1 a) (B1k := (secB1 (ampBa δ k F ψt a) (ahat a ψ c)).re) (F := F) (ψt := ψt) (E := E)
    (Hval := -hhatProf P c d x * Real.exp (c * Lfun x)) (kappaComb * sigmaHat P0 c x) (tauReg P0 c a)
    hcexp hxx₀ hah' hσ0.le hδpos.le hHank' hEeq rfl hv rfl hτ0 hτ1' hP hS hδle hBd hB1b hOx hahs hline hsad hEb
  have hCcpF : Ccp ≤ Cfin := by linarith only [hCfindef, hCBfull0, hKE, hCg]
  have hCBF : CBfull ≤ Cfin := by linarith only [hCfindef, hCcp0, hKE, hCg]
  have hKEF : KE ≤ Cfin := by linarith only [hCfindef, hCcp0, hCBfull0, hCg]
  have hCgF : Cg ≤ Cfin := by linarith only [hCfindef, hCcp0, hCBfull0, hKE]
  refine ⟨hpos, hder.trans hCcpF, ?_, ?_, ?_, ?_⟩
  · exact hB1d.trans (mul_le_mul_of_nonneg_right hCBF hp23)
  · intro hxi
    exact abs_le_mul_mono' hCcp0 hCcpF (hclose hxi)
  · intro hchi
    exact abs_le_mul_mono' hCcp0 hCcpF (hband hchi)
  · dsimp only
    refine ⟨fun hv1 => ?_, fun hv1 => ?_⟩
    · refine (HEx.1 hv1).trans (mul_le_mul_of_nonneg_right hKEF ?_)
      have hlog := Real.log_nonneg hc1c
      positivity
    · refine (HEx.2 hv1).trans ?_
      have hCg0 : 0 < Cg := by linarith only [hCg]
      have hCf0 : 0 < Cfin := by linarith only [hCfin1]
      have he : Real.exp (-(|kappaComb * sigmaHat P0 c x| ^ (3 / 2 : ℝ) / Cg)) ≤
          Real.exp (-(|kappaComb * sigmaHat P0 c x| ^ (3 / 2 : ℝ) / Cfin)) := by
        refine Real.exp_le_exp.mpr ?_
        have : |kappaComb * sigmaHat P0 c x| ^ (3 / 2 : ℝ) / Cfin ≤
            |kappaComb * sigmaHat P0 c x| ^ (3 / 2 : ℝ) / Cg :=
          div_le_div_of_nonneg_left (by positivity) hCg0 hCgF
        linarith only [this]
      have hY : 0 ≤ c ^ (-(2 / 3) : ℝ) * Real.exp (-(|kappaComb * sigmaHat P0 c x| ^ (3 / 2 : ℝ) / Cg)) +
          c ^ (-(3 / 2) : ℝ) := by positivity
      calc _ ≤ Cfin * (c ^ (-(2 / 3) : ℝ) * Real.exp (-(|kappaComb * sigmaHat P0 c x| ^ (3 / 2 : ℝ) / Cg)) +
              c ^ (-(3 / 2) : ℝ)) := by
            rw [mul_comm KE, mul_comm Cfin]
            exact mul_le_mul_of_nonneg_left hKEF hY
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ hCf0.le
            have : 0 ≤ c ^ (-(2 / 3) : ℝ) := hp23
            nlinarith only [mul_le_mul_of_nonneg_left he this]

end

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.e4_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e4_of

end FormalResearch.ModularBootstrap.FiveTerm
