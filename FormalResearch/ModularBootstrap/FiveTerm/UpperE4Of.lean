module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Cpre
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Point
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Links
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Prelim
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Ibp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperTauWindow
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpHankel
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBCWindow
public import FormalResearch.ModularBootstrap.FiveTerm.UpperTipLinkNeg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Ext

/-!
# `E4` from `E0, E1, E2, E0ii'` and the tip link (`cts:regI-vdC`, Lemma C11 (2))

`e4` assembles every clause of `E4`.  Over the `UniformEst` shell it combines

* `upperE4_cpre` (all non-`Ẽ` clauses, the explicit amplitude data `(F, ψt)` with `F` the comb remainder of `E2`, the Hankel identity of
  `-ĥ_0 e^{c'L}` for this `F`),
* `upperIbp_s5` (the three-piece decomposition of the edge integral, the line and saddle bounds for the segment remainder, the bound for `E`),
* `e4_links` (the `C_pre`, `C^up_sub`, `B_1` links at the Hankel parameter `k_x = 4π c x/3`),
* `upperB1_precision_generic` (`B_1 ∈ C¹`, `|B_1| + |B_1'| ≤ C c^{-2/3}`),
* `tau_window` (`σ_δ(a(x)) ≍ δ`), the tip chart, `etilde_E4_point` (both `Ẽ` clauses).

The tip link `a(x) = -K τ(x)` (`K = 2^{2/3} β_tip`, `τ = langerTau`) near `ξ_*` on both sides of the turning point
(`upperTip_link`: `x ≥ ξ_*` from `upperTip_chart`, `x < ξ_*` from `UpperTipLinkNeg`) identifies the Airy argument `v = κ_comb σ̂(x)` of `E4`
with `-(c^{2/3} â)/2^{2/3}` (`vhat_eq`).
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.ModularBootstrap.Upper.Comb

noncomputable section

/-- **`E4`.**  Class: proved from `E0, E1, E2, E0ii'` (the tip link through the turning point is `upperTip_link`). -/
theorem e4 (h0 : E0) (h1 : E1) (h2 : E2) (h0' : E0ii') : E4 := by
  obtain ⟨rc, Ψ, α, hrc, hΨ0, hα, Hcpre⟩ := upperE4_cpre h0 h1 h2
  obtain ⟨rT, hrT, hTL⟩ := upperTip_link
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

/-- **General-weight `E4`: Region-I secant Laplace-Airy representation**
(`constant_term_universality.tex`, `ctu:upper-transfer`; `constant_term_slit_strip.tex`, Lemma C11 (2),
`cts:regI-vdC`). -/
def E4Of (D : UpperDatum) : Prop := UniformEst fun rs C P c d =>
  let P0 := P.toCutoffParams
  let δ := delta P0 c
  ∃ Cpre B1 : ℝ → ℝ, ContDiff ℝ 1 Cpre ∧ ContDiff ℝ 1 B1 ∧
    (∀ x : ℝ, xiStar - rs ≤ x → x ≤ UpperE1.xsplitOf D.toOuterTipDatum P0 c →
        0 < Cpre x ∧ |deriv Cpre x| ≤ C ∧
        |B1 (aOfX x)| + |deriv B1 (aOfX x)| ≤ C * c ^ (-(2 / 3) : ℝ) ∧
        (xiStar ≤ x →
          |Cpre x - 2 * Real.sqrt (2 / (3 * x)) * (D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re| ≤
            C * (δ + c⁻¹) * (2 * Real.sqrt (2 / (3 * x)) * |(D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re|)) ∧
        (UpperE1.chi1Of D.toOuterTipDatum P0 c d ≤ x →
          |Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π *
                (kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P0 c x) ^ (-(1 / 2) : ℝ)) -
              combAmpOf D.toOuterStripDatum δ x * Rdel δ x| ≤
            C * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * (kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P0 c x)⁻¹) *
              (combAmpOf D.toOuterStripDatum δ x * Rdel δ x)) ∧
        (let v := kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P0 c x
         let τr := tauReg P0 c (aOfX x)
         let Etilde := -hhatProfOf D P c d x * Real.exp (c * Lfun x) - Cpre x * c ^ (1 / 3 : ℝ) * Ihalf (-v) τr -
             D.CsubUp x * c ^ (-(1 / 3) : ℝ) * J32 v τr -
             4 * π * Real.sqrt (2 * π / (3 * x)) * B1 (aOfX x) * Special.airyAi (-v) * Special.airyAi' (-v) *
               (if 1 ≤ v then 1 else 0)
         (-1 < v → |Etilde| ≤ C * (c ^ (-(2 / 3) : ℝ) * (1 + max v 0) ^ (-(1 / 2) : ℝ) + c⁻¹ +
              c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + max v 0) ^ (1 / 2 : ℝ) *
                Real.exp (-(2 ^ (2 / 3 : ℝ) * τr * max v 0)))) ∧
         (v ≤ -1 → |Etilde| ≤ C * (c ^ (-(2 / 3) : ℝ) * Real.exp (-(|v| ^ (3 / 2 : ℝ) / C)) +
              c ^ (-(3 / 2) : ℝ)))))

/-- **General-weight `E4` from `E0Of`, `E1Of`, `E2Of`, `E0ii'Of`** (`ctu:upper-transfer`, `cts:regI-vdC`). -/
theorem e4Of_of_inputs (D : UpperDatum) (h0 : UpperE0.E0Of D.toOuterTipDatum) (h1 : UpperE1.E1Of D)
    (h2 : UpperE2.E2Of D) (h0' : UpperE0.E0ii'Of D.toOuterTipDatum) : E4Of D := by
  obtain ⟨rc, Ψ, α, hrc, hΨ0, hα, Hcpre⟩ := upperE4_cpreOf D h0 h0' h1 h2
  obtain ⟨rT, hrT, hTL⟩ := upperTip_link
  obtain ⟨rbar5, hrbar5, H5⟩ := upperIbp_s5Of D 1 Ψ
  obtain ⟨r₀L, hr₀L, HL⟩ := e4_linksOf D h0 h0'
  obtain ⟨r₀B, kB, hr₀B, hkB, HB⟩ := upperB1_precision_genericOf D h0 h0'
  obtain ⟨kH, hkH, hHankAll⟩ := upperIbp_hHankOf D 1
  obtain ⟨rτ, δτ, Cτ, hrτ, hδτ, hCτ1, Hτ⟩ := tau_window
  obtain ⟨rt, κt, a₁t, hrt, hκt, ha₁t, Hchart⟩ := upperTip_chart
  obtain ⟨-, τ0, CE0, hτ0, hCE0, hE0⟩ := h0
  have hβ := betaTip_pos
  have hKpos : 0 < (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip := by positivity
  have hξ := xiStar_pos
  set rS : ℝ := min (min (min rc rbar5) (min r₀L r₀B)) (psiKtip * τ0) with hrSdef
  have hψK : 0 < psiKtip * τ0 := by unfold psiKtip; positivity
  have hrS : 0 < rS := lt_min (lt_min (lt_min hrc hrbar5) (lt_min hr₀L hr₀B)) hψK
  have hrS_c : rS ≤ rc := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hrS_5 : rS ≤ rbar5 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hrS_L : rS ≤ r₀L := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hrS_B : rS ≤ r₀B := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hrS_K : rS ≤ psiKtip * τ0 := min_le_right _ _
  set s₁ : ℝ := min 1 (rS / 5) with hs₁def
  have hs₁ : 0 < s₁ := lt_min one_pos (by positivity)
  have hs₁1 : s₁ ≤ 1 := min_le_left _ _
  have hs₁r : s₁ ≤ rS / 5 := min_le_right _ _
  have hs20 : 20 * s₁ ^ 2 ≤ rS ^ 2 := by nlinarith only [hs₁r, hs₁, hrS]
  obtain ⟨η₅, δ₅, hη₅, hδ₅, H5a⟩ := H5 rS hrS hrS_5
  obtain ⟨k5, CR, CE5, c5, CK, CV, CS, hk5, hCR, hCE5, hc5, hCK, hCV, hCS, H5b⟩ := H5a s₁ hs₁ hs₁1 hs20
  obtain ⟨CL, Ck, Rk, rwL, δL, kL, hCL, hCk, hRk, hrwL, hδL, hkL, HLa⟩ := HL rS hrS hrS_L
  obtain ⟨CB, δB, hCB, hδB, HBa⟩ := HB rS hrS hrS_B
  set kAll : ℝ := max (max k5 kL) (max kB kH) with hkAlldef
  have hkAll8 : 8 ≤ kAll := hk5.trans ((le_max_left _ _).trans (le_max_left _ _))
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
  obtain ⟨r0, hr0, H1⟩ := Hcpre ρ hρ
  refine ⟨r0, hr0, fun rs hrs hrsr => ?_⟩
  obtain ⟨R, hR, H2⟩ := H1 rs hrs hrsr
  refine ⟨R, hR, fun P0 hP0 => ?_⟩
  obtain ⟨Ccp, hCcp, H3⟩ := H2 P0 hP0
  have hCcp0 : 0 < Ccp := by linarith only [hCcp]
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
  obtain ⟨KE, Cg, hKE, hCg, HE⟩ := etilde_E4_point_gen C₁ Cx hC₁1 hCx hs₁ hs₁1 hx₀ hCK hCV hCS hCR hCE5 hc5
  have hCBfull0 : 0 ≤ CBfull := by positivity
  set Cfin : ℝ := 1 + Ccp + CBfull + KE + Cg with hCfindef
  have hCfin1 : 1 ≤ Cfin := by linarith only [hCcp0, hCBfull0, hKE, hCg]
  refine ⟨Cfin, hCfin1, fun P hP hPR D_d hD => ?_⟩
  subst hP
  obtain ⟨c0, H4⟩ := H3 P rfl hPR D_d hD
  obtain ⟨c1, hc1th⟩ := eventually_atTop.mp
    (e4_thresholds P.toCutoffParams (Ccp := Ccp) (Ψ := Ψ) hs₁ hrS hδall hη₅ (zero_le_one.trans hCτ1))
  refine ⟨max (max c0 c1) (max kAll (3 * kAll / (4 * π * x₀))), fun c hc d hd => ?_⟩
  have hcc0 : c0 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcc1 : c1 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hckAll : kAll ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hckx : 3 * kAll / (4 * π * x₀) ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  obtain ⟨hc1', hδpos, hδ10, Cpre, F, ψt, hCpre, hAmp, hFdN, hFbN, hHank, hwin⟩ := H4 c hcc0 d hd
  obtain ⟨hFd, hFb, hFh, hF0, hFre, hψd, hψb, hψα, hψ0⟩ := hAmp
  obtain ⟨hcexp, hδa, hηδ, hΨ1, hΨ2, hM1, hτ1, hσ2⟩ := hc1th c hcc1
  set P0 : CutoffParams := P.toCutoffParams with hP0def
  set δ : ℝ := delta P0 c with hδdef
  have hc0 : 0 < c := by linarith only [hc1']
  have hc1c : 1 ≤ c := hc1'.le
  have hckL : kL ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hckAll
  have hckB : kB ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hckAll
  have hlam0 : 0 ≤ lam c := by unfold lam lambdaComb; exact Real.rpow_nonneg (by have := kTip_pos; positivity) _
  have hδ5 : δ < δ₅ := hδa.trans_le hδ₅'
  have hδL1 : δ < δL := hδa.trans_le hδL'
  have hδB1 : δ < δB := hδa.trans_le hδB'
  have hδτ1 : δ < δτ := hδa.trans_le hδτ'
  have hδ40' : δ < 1 / 40 := hδa.trans_le hδ40
  have hδ4 : δ < 1 / 4 := by linarith only [hδ40']
  have hψd' : DifferentiableOn ℂ ψt (ball (0 : ℂ) rS) := hψd.mono (ball_subset_ball hrS_c)
  have hψb' : ∀ a' ∈ ball (0 : ℂ) rS, ‖ψt a'‖ ≤ Ψ := fun a' ha' => hψb a' (ball_subset_ball hrS_c ha')
  have hFb1 : ∀ b : ℂ, |b.im - 1 / 2| < 1 / 16 → ‖F b‖ ≤ 1 := fun b hb => (hFbN b hb).trans hM1
  have hM0 : 0 ≤ Ccp * lam c := mul_nonneg hCcp0.le hlam0
  have hδCd : δ ≤ Cd * c ^ (-(2 / 3) : ℝ) := delta_le_rpow P0 hc1c
  have hMCm : Ccp * lam c ≤ Cm * c ^ (-(2 / 3) : ℝ) := by
    rw [lam_eq_rpow hc0, hCmdef, hkpdef]; ring_nf; exact le_refl _
  have hAg : A < gammaRad rS / 2 := by linarith only [hA2, hgr]
  obtain ⟨B1, hB1c, hB1eq, hB1bd⟩ := HBa δ hδpos hδB1 c (Ccp * lam c) Ψ α Cd Cm F ψt hckB hM0 hM1
    (by positivity) (by positivity) hα hδCd hMCm hΨ2 hFd hFb hψd' hψb' hψα A hA.le hAg
  refine ⟨Cpre, B1, hCpre, hB1c, fun x hx1 hx2 => ?_⟩
  obtain ⟨hxρ, hEq, hpos, hder, hclose, hband⟩ := hwin x hx1 hx2
  have hxT : |x - xiStar| < rT := hxρ.trans_le hρT
  have hxτ : |x - xiStar| < rτ := hxρ.trans_le hρτ
  have hxt : |x - xiStar| < rt := hxρ.trans_le hρt
  have hxL : |x - xiStar| < rwL := hxρ.trans_le hρL
  have hxA : |x - xiStar| < rwA := hxρ.trans_le hρA
  have hxξ : |x - xiStar| < xiStar / 2 := hxρ.trans_le hρξ
  have hxx₀ : x₀ ≤ x := by have := (abs_lt.mp hxξ).1; rw [hx₀def]; linarith only [this]
  have hx0 : 0 < x := lt_of_lt_of_le hx₀ hxx₀
  set a : ℝ := aOfX x with ha
  have haA : |a| < A := HA x hxA
  have hax : |a| ≤ s₁ ^ 2 / 4 := haA.le.trans hA1
  have haS : |a| < rS := by
    have h1 : s₁ ^ 2 / 4 ≤ s₁ / 4 := by nlinarith only [hs₁, hs₁1]
    linarith only [haA, hA1, h1, hs₁r, hrS]
  obtain ⟨-, -, hxp, -, -, -, -⟩ := Hchart x hxt
  have hxre : (virXPrime (a : ℂ)).re = x := by have : virXPrime ((a : ℝ) : ℂ) = (x : ℂ) := hxp; rw [this]; simp
  obtain ⟨⟨Ψc, hΨcd, hΨcr, hΨcb, -⟩, -⟩ := hE0 δ hδpos hδ4
  have heq := eq_psiTildeOf_of_agree D.toOuterTipDatum rfl hrS hα hτ0 hψd' hψα hΨcd hΨcr
  set K : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip with hKdef
  have hKpsi : psiKtip = K := rfl
  set ψ : ℝ := -K * UpperE0.psiDeltaOf D.toOuterTipDatum δ (-a / K) with hψdef
  have haτ : |-a / K| < τ0 := by
    rw [abs_div, abs_neg, abs_of_pos hKpos, div_lt_iff₀ hKpos]
    have : |a| < psiKtip * τ0 := haS.trans_le hrS_K
    rw [hKpsi] at this; linarith only [this]
  have hψa : ψt (a : ℂ) = (ψ : ℂ) := by
    have ham : (a : ℂ) ∈ ball (0 : ℂ) (min rS (K * τ0)) := by
      rw [min_eq_left (by rwa [← hKpsi])]
      exact mem_ball_zero_iff.mpr (by rwa [Complex.norm_real, Real.norm_eq_abs])
    rw [heq (a : ℂ) ham]
    unfold psiTilde
    rw [show -(a : ℂ) / (K : ℂ) = ((-a / K : ℝ) : ℂ) by push_cast; ring, hΨcr _ haτ, hψdef]; push_cast; ring
  have hlink : a = -K * langerTau x := hTL x hxT
  have hv : kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P0 c x = -(c ^ (2 / 3 : ℝ) * (a + ψ / c)) / (2 : ℝ) ^ (2 / 3 : ℝ) :=
    vhatOf_eq D.toOuterTipDatum hc0 hlink hψdef
  obtain ⟨⟨hσlo, hσhi⟩, -⟩ := Hτ 0 δ x hδpos hδτ1 hxτ
  set σ : ℝ := sigmaDelta δ a with hσdef
  have hσ0 : 0 < σ := lt_of_lt_of_le (div_pos hδpos (by linarith only [hCτ1])) hσlo
  have hτ0 : 0 < c ^ (1 / 3 : ℝ) * σ := by positivity
  have hτ1' : c ^ (1 / 3 : ℝ) * σ < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hσhi (by positivity)) hτ1
  have hσ2' : ‖-((σ : ℝ) : ℂ) ^ 2‖ ≤ rS ^ 2 / 8 := by
    rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hσ0.le]
    exact (pow_le_pow_left₀ hσ0.le hσhi 2).trans hσ2
  set k : ℝ := 4 * π * c * x / 3 with hkdef
  have hkAll_le : kAll ≤ k := by
    have h1 : kAll ≤ 4 * π * c * x₀ / 3 := by
      have hden : 0 < 4 * π * x₀ := by have := Real.pi_pos; positivity
      have := (div_le_iff₀ hden).mp hckx
      linarith
    have h2 : 4 * π * c * x₀ / 3 ≤ 4 * π * c * x / 3 := by have := Real.pi_pos; gcongr
    exact h1.trans h2
  have hk5_le : k5 ≤ k := ((le_max_left _ _).trans (le_max_left _ _)).trans hkAll_le
  have hkL_le : kL ≤ k := ((le_max_right _ _).trans (le_max_left _ _)).trans hkAll_le
  have hkH_le : kH ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hkAll_le
  have hHank' := hHankAll (s₁ := s₁) hδpos hδ40' hkH_le hFdN hFb1 hxre (hHank x hx0)
  obtain ⟨E, hEeq, hEb, hline, hsad⟩ := H5b δ k c a ψ F ψt hδpos hδ5 hηδ hk5_le hc1c hax hΨ1 hFdN hFb1 hψd' hψb' hψa
  have hψabs : |ψ| ≤ Ψ := by
    have := hψb' (a : ℂ) (mem_ball_zero_iff.mpr (by rwa [Complex.norm_real, Real.norm_eq_abs]))
    rwa [hψa, Complex.norm_real, Real.norm_eq_abs] at this
  have hψc : |ψ| / c ≤ s₁ ^ 2 / 4 := by rw [div_le_iff₀ hc0]; nlinarith only [hψabs, hΨ1]
  have hah : ‖ahat a ψ c‖ ≤ s₁ ^ 2 / 2 := by
    unfold ahat; refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hc0]
    linarith only [hax, hψc]
  have hah8 : ‖-ahat a ψ c‖ ≤ rS ^ 2 / 8 := by rw [norm_neg]; nlinarith only [hah, hs20]
  have hahs : a + ψ / c ≤ s₁ ^ 2 / 2 := by
    have h2 : |a + ψ / c| ≤ s₁ ^ 2 / 2 := by
      have e : (((a + ψ / c : ℝ)) : ℂ) = ahat a ψ c := by unfold ahat; push_cast; ring
      have := hah; rwa [← e, Complex.norm_real, Real.norm_eq_abs] at this
    linarith only [le_abs_self (a + ψ / c), h2]
  have hah' : -(s₁ ^ 2 / 2) ≤ a := by linarith only [neg_abs_le a, hax, sq_nonneg s₁]
  obtain ⟨hPk, hSk, hBk⟩ := HLa δ hδpos hδL1 c (Ccp * lam c) Ψ α F ψt hckL hM0 hM1 hα hΨ2 hFd hFb hFh hFre hψd' hψb' hψα x
    hxL ψ k hkL_le hψa haS hah8 hσ2'
  have hCpx : Cpre x = cpreExpOf D δ c c F ψt x := hEq.eq_of_nhds
  have hOx : 2 * Real.sqrt (2 * π / (3 * x)) ≤ Cx := sqrt_two_pi_le hx₀ hxx₀
  have hOx' : 2 * Real.sqrt (2 / (3 * x)) ≤ Cx := (sqrt_two_div_le hx0).trans hOx
  have hKA : Ck * Real.exp (Ccp * lam c + Ψ * Rk) * (1 / k + 1 / c) ≤ Ck * Ee * kc * c⁻¹ :=
    klink_arith (x₀ := x₀) (x := x) (c := c) (Ck := Ck) (M := Ccp * lam c) (Ψ := Ψ) (R := Rk) hx₀ hxx₀ hc0 hCk.le hM1
  have hKA0 : 0 ≤ Ck * Real.exp (Ccp * lam c + Ψ * Rk) * (1 / k + 1 / c) := by positivity
  have hP : |2 * Real.sqrt (2 / (3 * x)) * (secC0 (ampBaOf D δ k F ψt a) (ahat a ψ c)).re - Cpre x| ≤ C₁ * c⁻¹ := by
    rw [hCpx]; refine hPk.trans ?_
    calc 2 * Real.sqrt (2 / (3 * x)) * (Ck * Real.exp (Ccp * lam c + Ψ * Rk) * (1 / k + 1 / c)) ≤
          Cx * (Ck * Ee * kc * c⁻¹) := mul_le_mul hOx' hKA hKA0 hCx
      _ = CP * c⁻¹ := by rw [hCPdef]; ring
      _ ≤ C₁ * c⁻¹ := mul_le_mul_of_nonneg_right hC₁P (by positivity)
  have hS : |-2 * Real.sqrt (2 * π / (3 * x)) *
        (secC1 (ampBaOf D δ k F ψt a) rS (ahat a ψ c) (σ : ℂ)).re - D.CsubUp x| ≤ C₁ * (δ + c⁻¹) := by
    refine hSk.trans ?_
    have hM2 : (Ccp * lam c) ^ 2 ≤ Ccp ^ 2 * kp ^ 2 * c⁻¹ := by
      rw [mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left (lam_sq_le hc1c) (sq_nonneg _)
    have hT : 2 * Real.sqrt (2 * π / (3 * x)) *
        (3 * (Ck * Real.exp (Ccp * lam c + Ψ * Rk) * (1 / k + 1 / c)) / rS ^ 2) ≤ CSk * c⁻¹ := by
      have h3 : 3 * (Ck * Real.exp (Ccp * lam c + Ψ * Rk) * (1 / k + 1 / c)) / rS ^ 2 ≤
          3 * (Ck * Ee * kc * c⁻¹) / rS ^ 2 := div_le_div_of_nonneg_right (by linarith only [hKA]) (by positivity)
      calc 2 * Real.sqrt (2 * π / (3 * x)) * (3 * (Ck * Real.exp (Ccp * lam c + Ψ * Rk) * (1 / k + 1 / c)) / rS ^ 2) ≤
            Cx * (3 * (Ck * Ee * kc * c⁻¹) / rS ^ 2) := mul_le_mul hOx h3 (by positivity) hCx
        _ = CSk * c⁻¹ := by rw [hCSkdef]; ring
    have h1 : CL * (δ + 1 / c + (Ccp * lam c) ^ 2 + Ψ / c) ≤ CL * (δ + c⁻¹ * (1 + Ccp ^ 2 * kp ^ 2 + Ψ)) := by
      refine mul_le_mul_of_nonneg_left ?_ hCL.le; rw [one_div, div_eq_inv_mul]; nlinarith only [hM2]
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
    exact ((add_le_add h1 hT).trans hfin).trans (mul_le_mul_of_nonneg_right hC₁S (by positivity))
  have hB1a : B1 a = b1ExpOf D δ c c F ψt a := (hB1eq a ⟨(abs_lt.mp haA).1.le, (abs_lt.mp haA).2.le⟩).eq_of_nhds
  have hBd : |B1 a - (secB1 (ampBaOf D δ k F ψt a) (ahat a ψ c)).re| ≤ C₁ * c⁻¹ := by
    rw [hB1a, abs_sub_comm]; refine hBk.trans ?_
    calc 2 * (Ck * Real.exp (Ccp * lam c + Ψ * Rk) * (1 / k + 1 / c)) / rS ≤ 2 * (Ck * Ee * kc * c⁻¹) / rS :=
          div_le_div_of_nonneg_right (by linarith only [hKA]) hrS.le
      _ = CBk * c⁻¹ := by rw [hCBkdef]; ring
      _ ≤ C₁ * c⁻¹ := mul_le_mul_of_nonneg_right hC₁Bk (by positivity)
  have hB1d := hB1bd a ⟨(abs_lt.mp haA).1.le, (abs_lt.mp haA).2.le⟩
  have hp23 : 0 ≤ c ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
  have hB1b : |B1 a| ≤ C₁ * c ^ (-(2 / 3) : ℝ) :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hB1d.trans (mul_le_mul_of_nonneg_right hC₁Bf hp23))
  have hδle : δ ≤ C₁ * c⁻¹ * Real.log c := by
    rw [show δ = P0.Kδ * c⁻¹ * Real.log c by rw [hδdef]; unfold delta; rw [Real.rpow_neg_one]]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁K (by positivity)) (Real.log_nonneg hc1c)
  have HEx := HE (B := ampBaOf D δ k F ψt a) (δ := δ) (c := c) (a := a) (ψ := ψ) (rs := rS) (x := x)
    (Cpre := Cpre x) (Csub := D.CsubUp x) (B1 := B1 a) (B1k := (secB1 (ampBaOf D δ k F ψt a) (ahat a ψ c)).re)
    (Ep := edgePiecesOf D δ k c a s₁ F) (Rm := remIntOf D δ k c a ψ s₁ rS F ψt) (E := E)
    (Hval := -hhatProfOf D P c d x * Real.exp (c * Lfun x)) (kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P0 c x) (tauReg P0 c a)
    hcexp hxx₀ hah' hσ0.le hδpos.le hHank' hEeq rfl hv rfl hτ0 hτ1' hP hS hδle hBd hB1b hOx hahs hline hsad hEb
  have hCcpF : Ccp ≤ Cfin := by linarith only [hCfindef, hCBfull0, hKE, hCg]
  have hCBF : CBfull ≤ Cfin := by linarith only [hCfindef, hCcp0, hKE, hCg]
  have hKEF : KE ≤ Cfin := by linarith only [hCfindef, hCcp0, hCBfull0, hCg]
  have hCgF : Cg ≤ Cfin := by linarith only [hCfindef, hCcp0, hCBfull0, hKE]
  refine ⟨hpos, hder.trans hCcpF, hB1d.trans (mul_le_mul_of_nonneg_right hCBF hp23),
    fun hxi => abs_le_mul_mono' hCcp0 hCcpF (hclose hxi),
    fun hchi => abs_le_mul_mono' hCcp0 hCcpF (hband hchi), ?_⟩
  dsimp only
  refine ⟨fun hv1 => (HEx.1 hv1).trans (mul_le_mul_of_nonneg_right hKEF (by have := Real.log_nonneg hc1c; positivity)),
    fun hv1 => ?_⟩
  refine (HEx.2 hv1).trans ?_
  have hCg0 : 0 < Cg := by linarith only [hCg]
  have hCf0 : 0 < Cfin := by linarith only [hCfin1]
  have he : Real.exp (-(|kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P0 c x| ^ (3 / 2 : ℝ) / Cg)) ≤
      Real.exp (-(|kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P0 c x| ^ (3 / 2 : ℝ) / Cfin)) := by
    refine Real.exp_le_exp.mpr ?_
    have := div_le_div_of_nonneg_left (by positivity : 0 ≤ |kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P0 c x| ^ (3 / 2 : ℝ)) hCg0 hCgF
    linarith only [this]
  have hY : 0 ≤ c ^ (-(2 / 3) : ℝ) * Real.exp (-(|kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P0 c x| ^ (3 / 2 : ℝ) / Cg)) +
      c ^ (-(3 / 2) : ℝ) := by positivity
  calc _ ≤ Cfin * (c ^ (-(2 / 3) : ℝ) * Real.exp (-(|kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P0 c x| ^ (3 / 2 : ℝ) / Cg)) +
          c ^ (-(3 / 2) : ℝ)) := by rw [mul_comm KE, mul_comm Cfin]; exact mul_le_mul_of_nonneg_left hKEF hY
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_left he hp23]) hCf0.le

/-- Bridge: `E4Of virasoroUpperDatum` implies the Virasoro `E4` (`cts:regI-vdC`). -/
theorem e4_of_virasoro (h : E4Of virasoroUpperDatum) : E4 := by
  obtain ⟨r0, hr0, hR⟩ := h
  obtain ⟨ρψ, hρψ, hψeq⟩ := UpperE0.psiDeltaOf_virasoro_eq_near
  obtain ⟨rT, hrT, hTL⟩ := upperTip_link
  have hKpos : 0 < (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip := by have := betaTip_pos; positivity
  obtain ⟨rA, hrA, hAL⟩ := aOfX_abs_lt ((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip * ρψ) (mul_pos hKpos hρψ)
  set r0' : ℝ := min r0 (min rT rA / 2)
  have hr0' : 0 < r0' := lt_min hr0 (half_pos (lt_min hrT hrA))
  refine ⟨r0', hr0', fun rs hrs hrsr => ?_⟩
  have hrs_r0 : rs ≤ r0 := hrsr.trans (min_le_left _ _)
  have hrs_TA : rs < min rT rA := by
    have h1 : rs ≤ min rT rA / 2 := hrsr.trans (min_le_right _ _)
    have h2 : 0 < min rT rA := lt_min hrT hrA
    linarith
  obtain ⟨R, hRpos, hRP⟩ := hR rs hrs hrs_r0
  refine ⟨⟨min (kTip / 10) R.ν0max, R.Kmin, R.CIlin, R.n0min⟩, lt_min (by have := kTip_pos; positivity) hRpos,
    fun P0 hP0 => ?_⟩
  have hν : P0.ν0 ≤ kTip / 10 := hP0.1.trans (min_le_left _ _)
  have hP0' : R.ok0 P0 := ⟨hP0.1.trans (min_le_right _ _), hP0.2⟩
  obtain ⟨C, hC, hP⟩ := hRP P0 hP0'
  obtain ⟨c1m, _, hm⟩ := UpperE1.mid_point P0 hν
  refine ⟨C, hC, fun P hPP hok Db hDb => ?_⟩
  subst hPP
  obtain ⟨c0, hc0⟩ := hP P rfl ⟨hP0', hok.2.1, hok.2.2⟩ Db hDb
  refine ⟨max (max c0 c1m) (max (2 / P.ν0 + 1) 1), fun c hc d hd => ?_⟩
  have hc_c0 : c0 ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hc_cm : c1m ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hcν : 2 / P.ν0 ≤ c := by have := ((le_max_left _ _).trans (le_max_right _ _)).trans hc; linarith
  have hcpos : 0 < c := lt_of_lt_of_le one_pos (((le_max_right _ _).trans (le_max_right _ _)).trans hc)
  have hsh : ∀ j : ℕ, xiStar ≤ chiSh P.toCutoffParams c ((j + 2 : ℕ) : ℝ) := fun j =>
    (UpperE1.chiSh_spec_half P.toCutoffParams hcpos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])).1.le
  have hct : ∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P.toCutoffParams c → xiStar ≤ chiTilde P.toCutoffParams c (k : ℝ) :=
    fun k hk2 hkN => (hm c hc_cm k hk2 hkN).1.le
  have hN1 : (1 / 2 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by linarith [(UpperE1.nsplit_ge P.toCutoffParams hcν).1]
  have hxsp : UpperE1.xsplitOf virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c = xsplit P.toCutoffParams c := by
    rw [virasoroUpperDatum_toOuterTipDatum]
    exact UpperE1.xsplitOf_virasoro P.toCutoffParams c (UpperE1.chiSh_spec_half P.toCutoffParams hcpos hN1).1.le
  have hchi1 : UpperE1.chi1Of virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c d = chi1 P.toCutoffParams c d := by
    rw [virasoroUpperDatum_toOuterTipDatum]; exact UpperE1.chi1Of_virasoro P.toCutoffParams c d
  have hhat := hhatProfOf_virasoro P c d hsh hct
  have hsig_pt : ∀ x : ℝ, xiStar - rs ≤ x →
      UpperE1.sigmaHatOf virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c x = sigmaHat P.toCutoffParams c x := by
    intro x hx1
    rw [virasoroUpperDatum_toOuterTipDatum]
    rcases le_or_gt xiStar x with hge | hlt
    · exact UpperE1.sigmaHatOf_virasoro P.toCutoffParams c hge
    · have hdist : |x - xiStar| < min rT rA := by
        rw [abs_lt]; constructor <;> linarith
      have hT : aOfX x = -((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip) * langerTau x :=
        hTL x (hdist.trans_le (min_le_left _ _))
      have hA : |aOfX x| < (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip * ρψ :=
        hAL x (hdist.trans_le (min_le_right _ _))
      have hτlt : |langerTau x| < ρψ := by
        rw [hT, abs_mul, abs_neg, abs_of_pos hKpos] at hA
        exact lt_of_mul_lt_mul_left hA hKpos.le
      unfold UpperE1.sigmaHatOf sigmaHat UpperE1.tauHatOf tauHat
      rw [hψeq (delta P.toCutoffParams c) (langerTau x) hτlt]
  have hcomb : combAmpOf virasoroUpperDatum.toOuterStripDatum = combAmp := combAmpOf_virasoro
  have hB0 : virasoroUpperDatum.B0ev = B0ev := rfl
  have hCsub : virasoroUpperDatum.CsubUp = CsubUp := rfl
  obtain ⟨Cpre, B1, hCpre, hB1, hpts⟩ := hc0 c hc_c0 d hd
  refine ⟨Cpre, B1, hCpre, hB1, fun x hx1 hx2 => ?_⟩
  have hpt := hpts x hx1 (by rwa [hxsp])
  have hsigx := hsig_pt x hx1
  simpa only [hchi1, hhat, hsigx, hcomb, hB0, hCsub] using hpt

end

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.e4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e4

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.e4Of_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e4Of_of_inputs

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.e4_of_virasoro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e4_of_virasoro

end FormalResearch.ModularBootstrap.FiveTerm
