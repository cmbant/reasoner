module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatPw
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Unif
public import FormalResearch.ModularBootstrap.FiveTerm.UpperTipLink

/-! # A5 step (3.2b): jets of the chart derivative and of the `E_odd` amplitude

`vprime_jets`: on `[ξ_* - ρ, ξ_* + 1]` the chart derivative `v' = κ σ̂' = (κ/λ) τ̂'` is differentiable with `|v''| <= (κ M / k_0) c^{2/3}`
(`tauHat_lip2_unifOf`).  `amp_jets`: the amplitude `A(x) = 4π √(2π/(3x)) B_1(a(x))` is differentiable near the tip with `|A| <= K_a M` and `|A'| <= K_1 M` when
`|B_1(a(x))|, |B_1'(a(x))| <= M` (`aOfX` is `C^1` with `|a'| <= 1/κ`, `upperTip_chart`).  Class: proved. -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatJets

open UpperDesign OuterStrip FormalResearch.Special

/-- General-weight jets of the chart derivative `v' = κ (σ̂^{(D)})'` on `[ξ_* - ρ, ξ_* + 1]`
over `D : OuterTipDatum` (`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem vprime_jetsOf (D : OuterTipDatum) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ P : CutoffParams, ∃ M c1 : ℝ, 0 < M ∧ 1 ≤ c1 ∧
      ∀ c : ℝ, c1 ≤ c → ∀ t ∈ Icc (xiStar - ρ) (xiStar + 1),
        HasDerivAt (fun y => kappaComb * deriv (UpperE1.sigmaHatOf D P c) y)
          (deriv (fun y => kappaComb * deriv (UpperE1.sigmaHatOf D P c) y) t) t ∧
        |deriv (fun y => kappaComb * deriv (UpperE1.sigmaHatOf D P c) y) t| ≤
          (kappaComb * M / kTip ^ (-(2 / 3) : ℝ)) * c ^ (2 / 3 : ℝ) := by
  obtain ⟨ρ, hρ, hρξ, h⟩ := UpperE7.tauHat_lip2_unifOf D
  refine ⟨ρ, hρ, hρξ, fun P => ?_⟩
  obtain ⟨M, c1, hM, hc1, hh⟩ := h P
  refine ⟨M, c1, hM, hc1, fun c hc t ht => ?_⟩
  obtain ⟨hd1, hd2, hb, -⟩ := hh c hc t ht
  have hc0 : 0 < c := by linarith only [hc1, hc]
  have hla := UpperE7.lam_pos' hc0
  have hfun : (fun y => kappaComb * deriv (UpperE1.sigmaHatOf D P c) y) =
      fun y => (kappaComb / lam c) * deriv (UpperE1.tauHatOf D P c) y := by
    funext y
    unfold UpperE1.sigmaHatOf
    rw [deriv_div_const]; ring
  rw [hfun]
  have hder : HasDerivAt (fun y => (kappaComb / lam c) * deriv (UpperE1.tauHatOf D P c) y)
      ((kappaComb / lam c) * deriv (deriv (UpperE1.tauHatOf D P c)) t) t := hd1.hasDerivAt.const_mul _
  have hk0 : 0 < kTip ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos kTip_pos _
  have hκ := kappaComb_pos
  refine ⟨by rw [hder.deriv]; exact hder, ?_⟩
  rw [hder.deriv, abs_mul, abs_of_pos (div_pos hκ hla)]
  have hlam : lam c = kTip ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ) := UpperE1.lam_eq hc0
  have hp : 0 < c ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hc0 _
  have e : kappaComb / lam c * M = kappaComb * M / kTip ^ (-(2 / 3) : ℝ) * c ^ (2 / 3 : ℝ) := by
    rw [hlam, Real.rpow_neg hc0.le (2 / 3)]
    have : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
    field_simp
  rw [← e]
  exact mul_le_mul_of_nonneg_left hb (div_pos hκ hla).le

theorem vprime_jets : ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ P : CutoffParams, ∃ M c1 : ℝ, 0 < M ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ t ∈ Icc (xiStar - ρ) (xiStar + 1),
      HasDerivAt (fun y => kappaComb * deriv (sigmaHat P c) y)
        (deriv (fun y => kappaComb * deriv (sigmaHat P c) y) t) t ∧
      |deriv (fun y => kappaComb * deriv (sigmaHat P c) y) t| ≤
        (kappaComb * M / kTip ^ (-(2 / 3) : ℝ)) * c ^ (2 / 3 : ℝ) := by
  obtain ⟨ρ, hρ, hρξ, h⟩ := vprime_jetsOf virasoroOuterTipDatum
  obtain ⟨ρe, hρe, heq⟩ := UpperE7.virasoro_tip_window_eq
  refine ⟨min ρ (ρe / 2), lt_min hρ (half_pos hρe), (min_le_left _ _).trans_lt hρξ, fun P => ?_⟩
  obtain ⟨M, c1, hM, hc1, hh⟩ := h P
  refine ⟨M, c1, hM, hc1, fun c hc t ht => ?_⟩
  have ht1 : t ∈ Icc (xiStar - ρ) (xiStar + 1) := ⟨by linarith [ht.1, min_le_left ρ (ρe / 2)], ht.2⟩
  obtain ⟨hd, hbd⟩ := hh c hc t ht1
  have htgt : xiStar - ρe < t := by linarith [ht.1, min_le_right ρ (ρe / 2), hρe]
  have hσev : (fun y => kappaComb * deriv (UpperE1.sigmaHatOf virasoroOuterTipDatum P c) y) =ᶠ[nhds t]
      fun y => kappaComb * deriv (sigmaHat P c) y := by
    filter_upwards [Ioi_mem_nhds htgt] with y hy
    have hev' : UpperE1.sigmaHatOf virasoroOuterTipDatum P c =ᶠ[nhds y] sigmaHat P c := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      unfold UpperE1.sigmaHatOf sigmaHat
      rw [(heq P c z hz).1]
    rw [hev'.deriv_eq]
  refine ⟨?_, ?_⟩
  · rw [← hσev.deriv_eq]
    exact hd.congr_of_eventuallyEq hσev.symm
  · rwa [← hσev.deriv_eq]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatJets.vprime_jetsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vprime_jetsOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatJets.vprime_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vprime_jets

theorem sqrt_amp_eq {y : ℝ} (hy : 0 < y) :
    Real.sqrt (2 * π / (3 * y)) = Real.sqrt (2 * π / 3) * (Real.sqrt y)⁻¹ := by
  rw [show 2 * π / (3 * y) = (2 * π / 3) / y by field_simp, Real.sqrt_div (by positivity), div_eq_mul_inv]

/-- The amplitude `A(x) = 4π √(2π/(3x)) B_1(a(x))` of `E_odd` has first-derivative jets controlled by those of `B_1` at `a(x)`. -/
theorem amp_jets : ∃ rt Ka K1 : ℝ, 0 < rt ∧ 0 ≤ Ka ∧ 0 ≤ K1 ∧ ∀ B1 : ℝ → ℝ, ContDiff ℝ 1 B1 → ∀ M x : ℝ,
    |x - xiStar| < rt → |B1 (aOfX x)| ≤ M → |deriv B1 (aOfX x)| ≤ M →
      HasDerivAt (fun y => 4 * π * Real.sqrt (2 * π / (3 * y)) * B1 (aOfX y))
        (deriv (fun y => 4 * π * Real.sqrt (2 * π / (3 * y)) * B1 (aOfX y)) x) x ∧
      |4 * π * Real.sqrt (2 * π / (3 * x)) * B1 (aOfX x)| ≤ Ka * M ∧
      |deriv (fun y => 4 * π * Real.sqrt (2 * π / (3 * y)) * B1 (aOfX y)) x| ≤ K1 * M := by
  obtain ⟨rt, κ, a₁, hrt, hκ, ha₁, htip⟩ := upperTip_chart
  have hξ := xiStar_pos
  have hpi := Real.pi_pos
  set s0 : ℝ := Real.sqrt (xiStar / 2) with hs0
  have hs0p : 0 < s0 := Real.sqrt_pos.mpr (by positivity)
  set K0 : ℝ := 4 * π * Real.sqrt (2 * π / 3) with hK0
  have hK00 : 0 ≤ K0 := by positivity
  refine ⟨min rt (xiStar / 2), K0 * s0⁻¹, K0 * (1 / 2 * (s0⁻¹) ^ 3 + s0⁻¹ / κ), lt_min hrt (by positivity), by positivity,
    by positivity, fun B1 hB1 M x hx hM1 hM2 => ?_⟩
  have hxrt : |x - xiStar| < rt := lt_of_lt_of_le hx (min_le_left _ _)
  have hxξ : |x - xiStar| < xiStar / 2 := lt_of_lt_of_le hx (min_le_right _ _)
  have hxp : xiStar / 2 < x := by have := (abs_lt.mp hxξ).1; linarith only [this]
  have hx0 : 0 < x := by linarith only [hxp, hξ]
  obtain ⟨-, -, -, -, hcdA, hdA, -⟩ := htip x hxrt
  have hAd : HasDerivAt aOfX (deriv aOfX x) x := (hcdA.differentiableAt (by simp)).hasDerivAt
  have hBd : HasDerivAt B1 (deriv B1 (aOfX x)) (aOfX x) :=
    ((hB1.differentiable (by simp)) (aOfX x)).hasDerivAt
  have hcomp := hBd.comp x hAd
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hs0x : s0 ≤ Real.sqrt x := Real.sqrt_le_sqrt hxp.le
  have hinv : HasDerivAt (fun y => (Real.sqrt y)⁻¹) (-(1 / (2 * Real.sqrt x)) / (Real.sqrt x) ^ 2) x :=
    (Real.hasDerivAt_sqrt hx0.ne').inv hsx.ne'
  have heq : (fun y => 4 * π * Real.sqrt (2 * π / (3 * y)) * B1 (aOfX y)) =ᶠ[nhds x]
      fun y => K0 * (Real.sqrt y)⁻¹ * B1 (aOfX y) := by
    filter_upwards [Ioi_mem_nhds hx0] with y hy
    rw [sqrt_amp_eq (show 0 < y from hy), hK0]; ring
  have hd := ((hinv.const_mul K0).mul hcomp)
  have hAd' : HasDerivAt (fun y => 4 * π * Real.sqrt (2 * π / (3 * y)) * B1 (aOfX y))
      (K0 * (-(1 / (2 * Real.sqrt x)) / (Real.sqrt x) ^ 2) * B1 (aOfX x) +
        K0 * (Real.sqrt x)⁻¹ * (deriv B1 (aOfX x) * deriv aOfX x)) x := by
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    rfl
  have hsi : (Real.sqrt x)⁻¹ ≤ s0⁻¹ := inv_anti₀ hs0p hs0x
  have hsi0 : 0 ≤ (Real.sqrt x)⁻¹ := by positivity
  refine ⟨by rw [hAd'.deriv]; exact hAd', ?_, ?_⟩
  · have hval : 4 * π * Real.sqrt (2 * π / (3 * x)) * B1 (aOfX x) = K0 * (Real.sqrt x)⁻¹ * B1 (aOfX x) := by
      rw [sqrt_amp_eq hx0, hK0]; ring
    rw [hval, abs_mul, abs_mul, abs_of_nonneg hK00, abs_of_nonneg hsi0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsi hK00) hM1 (abs_nonneg _) (by positivity)
  · rw [hAd'.deriv]
    have e1 : -(1 / (2 * Real.sqrt x)) / (Real.sqrt x) ^ 2 = -(1 / 2) * ((Real.sqrt x)⁻¹) ^ 3 := by
      field_simp
    rw [e1]
    have h1 : |K0 * (-(1 / 2) * ((Real.sqrt x)⁻¹) ^ 3) * B1 (aOfX x)| ≤ K0 * (1 / 2 * (s0⁻¹) ^ 3) * M := by
      rw [abs_mul, abs_mul, abs_of_nonneg hK00, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_nonneg (by positivity : 0 ≤ ((Real.sqrt x)⁻¹) ^ 3)]
      have : ((Real.sqrt x)⁻¹) ^ 3 ≤ (s0⁻¹) ^ 3 := pow_le_pow_left₀ hsi0 hsi 3
      exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by norm_num)) hK00) hM1
        (abs_nonneg _) (by positivity)
    have h2 : |K0 * (Real.sqrt x)⁻¹ * (deriv B1 (aOfX x) * deriv aOfX x)| ≤ K0 * (s0⁻¹ / κ) * M := by
      rw [abs_mul, abs_mul, abs_of_nonneg hK00, abs_of_nonneg hsi0, abs_mul]
      have hda : |deriv aOfX x| ≤ 1 / κ := hdA
      calc K0 * (Real.sqrt x)⁻¹ * (|deriv B1 (aOfX x)| * |deriv aOfX x|) ≤ K0 * s0⁻¹ * (M * (1 / κ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsi hK00) (mul_le_mul hM2 hda (abs_nonneg _) ((abs_nonneg _).trans hM2))
              (by positivity) (by positivity)
        _ = K0 * (s0⁻¹ / κ) * M := by ring
    have := abs_add_le (K0 * (-(1 / 2) * ((Real.sqrt x)⁻¹) ^ 3) * B1 (aOfX x))
      (K0 * (Real.sqrt x)⁻¹ * (deriv B1 (aOfX x) * deriv aOfX x))
    nlinarith only [this, h1, h2]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatJets.amp_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms amp_jets

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatJets
