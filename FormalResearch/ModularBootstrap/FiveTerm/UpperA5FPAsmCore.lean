module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPAsmI2
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPInst

/-! # A5 assembly: the chart-level core inequality

For `c` with `s = λ/κ` small, a tip chart `G` and the data of `i2_reduce`, `fp_instance`: if the `I1` integral `I1` is within `E1` of `FP(Au, W)` for every `C²` amplitude `Au` equal to the
comb weight on `(0,W]`, then `|I1 + ∫ F gfin(V) - T(W)| ≤ E1 +` (the `gfin` shift budget) `+` (the `fp_instance` budget), `T(W) = slitVacuumMain c (y(hi))`.
Class: proved. -/

@[expose] public section

open Set MeasureTheory intervalIntegral Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPAsmCore

open UpperA5FPGfin UpperA5HatAssembly UpperA5FPGfinLoc UpperA5FPPhiCalc UpperA5FPAsmI2 UpperA5FPInst UpperA5FPTDecomp
  UpperA5WindowFinitePart UpperDesign UpperA5Slit UpperA5BandMean FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb FiveTerm.OuterStrip

theorem core_ineq_gen : ∃ L τ1 r0 : ℝ, 1 ≤ L ∧ 0 < τ1 ∧ 0 < r0 ∧
    ∀ (P : CutoffParams) {c : ℝ}, 0 < c → 0 < delta P c → delta P c ≤ 1 / 4 → lam c / kappaComb < r0 →
    ∀ s' : ℝ, lam c / kappaComb ≤ s' → delta P c ≤ s' → L * s' ≤ 1 / 2 →
    ∀ {G : ℝ → ℝ} {ε a lo hi W F0 F1 m M2 e0 d1 E1 η I1 : ℝ} {F e σ cw : ℝ → ℝ},
    (∀ t, -ε < t → 0 < G t ∧ langerTau (G t) = t ∧ 0 < deriv langerTau (G t) ∧
      HasDerivAt G (deriv langerTau (G t))⁻¹ t) →
    0 < ε → (∀ t, 0 ≤ t → G t = langerTauInv t) → G 0 = xiStar → 1 / 2 < a → lam c / kappaComb * a ≤ ε →
    ContDiffOn ℝ 1 F (Ioi 0) → ContDiff ℝ 2 e → 3 ≤ W → s' * W ≤ τ1 →
    0 < m → 0 ≤ e0 → e0 ≤ 1 / 4 → 0 ≤ d1 → d1 ≤ 1 / 4 → 0 ≤ η →
    (∀ w ∈ Icc (-(1 / 2) : ℝ) W, |e w| ≤ e0 ∧ |deriv e w| ≤ d1) →
    (∀ w ∈ Icc (-(1 / 2) : ℝ) W, kappaComb * σ (G (lam c / kappaComb * w)) = w + e w) →
    lo ≤ G (lam c / kappaComb * (-(1 / 2))) → G (lam c / kappaComb * W) = hi →
    (∀ u ∈ Icc lo (G (lam c / kappaComb * (-(1 / 2)))), kappaComb * σ u ≤ 0) →
    (∀ w ∈ Icc (-(1 / 2) : ℝ) W, m ≤ deriv langerTau (G (lam c / kappaComb * w))) →
    (∀ w ∈ Icc (-(1 / 2) : ℝ) W, |deriv (deriv langerTau) (G (lam c / kappaComb * w))| ≤ M2) →
    (∀ w ∈ Icc (-(1 / 2) : ℝ) W, |F (G (lam c / kappaComb * w))| ≤ F0) →
    (∀ w ∈ Icc (-(1 / 2) : ℝ) W, |deriv F (G (lam c / kappaComb * w))| ≤ F1) →
    (∀ w ∈ Ioc 0 W, |kGfin * phiOf F G (lam c / kappaComb) w * w ^ (-(1 / 2) : ℝ) -
        Tq c (yOfX (G (lam c / kappaComb * w))) (lam c / kappaComb * (deriv langerTau (G (lam c / kappaComb * w)))⁻¹)| ≤
      η * Tq c (yOfX (G (lam c / kappaComb * w))) (lam c / kappaComb * (deriv langerTau (G (lam c / kappaComb * w)))⁻¹)) →
    (∀ w ∈ Ioc 0 W, cw (langerTauInv (lam c / kappaComb * w)) =
      UpperA5WindowCombQuad.windowCombWeight P c (langerTauInv (lam c / kappaComb * w))) →
    (∀ Au : ℝ → ℝ, ContDiff ℝ 2 Au →
      (∀ w ∈ Ioc 0 W, Au w = cw (langerTauInv (lam c / kappaComb * w))) →
      |I1 - airyWindowFinitePart Au (Au 0) (deriv Au 0) W| ≤ E1) →
    |I1 + (∫ u in lo..hi, F u * gfin (kappaComb * σ u)) - slitVacuumMain c (yOfX hi)| ≤
      E1 + (kGfin * (3 * (2 * (F0 * (lam c / kappaComb / m)) * d1 +
            (F1 * (lam c / kappaComb / m) ^ 2 + F0 * ((lam c / kappaComb) ^ 2 * M2 / m ^ 3)) * e0) * √(W - 1) +
          2 * (F0 * (lam c / kappaComb / m)) * e0 / √(W - 1)) +
        4 * (F0 * (lam c / kappaComb / m)) * kGfin * e0 * W ^ (-(3 / 2) : ℝ)) +
      (2 * (1 / (2 * π)) * (55 * L ^ 2 * s' ^ 2) + 2 * (1 / (2 * π)) * (30 * L ^ 3 * s' ^ 2) +
        2 * (1 / (2 * π)) * (15 * L ^ 3 * delta P c * s') * Real.sqrt W + η * (4 * slitBandScale c) +
        2 / 3 * ((1 / (2 * π)) * (4 * L ^ 3 * s')) * W ^ (-(3 / 2) : ℝ) +
        2 * ((1 / (2 * π)) * (15 * L ^ 3 * s' ^ 2)) * W ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨L, τ1, r0, hL, hτ1, hr0, hfp⟩ := fp_instance
  refine ⟨L, τ1, r0, hL, hτ1, hr0, fun P c hc hδ0 hδ4 hsr s' hss' hδs' hLs G ε a lo hi W F0 F1 m M2 e0 d1 E1 η I1 F e σ cw
    hG hε hG0 hGξ ha hsa hFc he hW hsW hm he0 he0' hd1 hd1' hη heb hV hlo hhi hzero hτm hM2 hF0 hF1 hD2 hcw hI1 => ?_⟩
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hl : 0 < lam c := by unfold lam lambdaComb; exact Real.rpow_pos_of_pos (mul_pos kTip_pos hc) _
  have hs0 : 0 < lam c / kappaComb := div_pos hl hκ
  set s := lam c / kappaComb with hsdef
  have hW0 : 0 < W := by linarith only [hW]
  obtain ⟨g, hgc, hgeq⟩ := ext_C1 ha (phi_cd hs0 hG hsa hFc)
  have hgΦ : ∀ w ∈ Icc (0 : ℝ) W, g w = phiOf F G s w := fun w hw => hgeq w (by linarith only [hw.1, ha])
  have hxd : ∀ w ∈ Ioc (0 : ℝ) W, HasDerivAt (fun w => G (s * w)) (s * (deriv langerTau (G (s * w)))⁻¹) w :=
    fun w hw => UpperA5FPChartX.x_deriv (hG (s * w) (by nlinarith only [hs0, hw.1, hε])).2.2.2
  have hxc : ContinuousOn (fun w => G (s * w)) (Icc 0 W) := fun w hw => by
    have hw0 : 0 ≤ w := hw.1
    exact (UpperA5FPChartX.x_deriv (hG (s * w) (by nlinarith only [hs0, hw0, hε])).2.2.2).continuousAt.continuousWithinAt
  have hxinv : ∀ w ∈ Ioc (0 : ℝ) W, G (s * w) = langerTauInv (s * w) := fun w hw => hG0 _ (by nlinarith only [hs0, hw.1])
  have hD2' : ∀ w ∈ Ioc (0 : ℝ) W, |kGfin * g w * w ^ (-(1 / 2) : ℝ) -
      Tq c (yOfX (G (s * w))) (s * (deriv langerTau (G (s * w)))⁻¹)| ≤
      η * Tq c (yOfX (G (s * w))) (s * (deriv langerTau (G (s * w)))⁻¹) := fun w hw => by
    rw [hgΦ w ⟨hw.1.le, hw.2⟩]; exact hD2 w hw
  obtain ⟨Au, hAu2, hAuw, hbd⟩ := hfp P hc hδ0 hδ4 hsr s' hss' hδs' hLs (W := W) (by linarith only [hW]) hsW
    (xf := fun w => G (s * w)) (Φ := g) (η := η) hη hxc (by simpa using hGξ) hxinv hxd hgc.continuous hD2'
  have hJ : (∫ v in (0 : ℝ)..W, kGfin * g v * v ^ (-(1 / 2) : ℝ)) =
      ∫ w in (0 : ℝ)..W, phiOf F G s w * (kGfin * w ^ (-(1 / 2) : ℝ)) := by
    refine intervalIntegral.integral_congr (fun w hw => ?_)
    have hw' : w ∈ Icc (0 : ℝ) W := by rwa [uIcc_of_le hW0.le] at hw
    rw [hgΦ w hw']; ring
  rw [hJ] at hbd
  have h1 := hI1 Au hAu2 (fun w hw => (hAuw w hw).trans (hcw w hw).symm)
  have h2 := i2_reduce (V := fun u => kappaComb * σ u) hs0 hm hG ha hsa hFc he hW he0 he0' hd1 hd1' heb hV hlo hhi
    hzero hτm hM2 hF0 hF1
  simp only [hhi] at hbd
  set FPv := airyWindowFinitePart Au (Au 0) (deriv Au 0) W
  set J := ∫ w in (0 : ℝ)..W, phiOf F G s w * (kGfin * w ^ (-(1 / 2) : ℝ))
  set I2 := ∫ u in lo..hi, F u * gfin (kappaComb * σ u)
  have e : I1 + I2 - slitVacuumMain c (yOfX hi) = (I1 - FPv) + (I2 - J) + (FPv + J - slitVacuumMain c (yOfX hi)) := by ring
  rw [e]
  have := abs_add_three (I1 - FPv) (I2 - J) (FPv + J - slitVacuumMain c (yOfX hi))
  linarith only [this, h1, h2, hbd]


theorem core_ineq : ∃ L τ1 r0 : ℝ, 1 ≤ L ∧ 0 < τ1 ∧ 0 < r0 ∧
    ∀ (P : CutoffParams) {c : ℝ}, 0 < c → 0 < delta P c → delta P c ≤ 1 / 4 → lam c / kappaComb < r0 →
    ∀ s' : ℝ, lam c / kappaComb ≤ s' → delta P c ≤ s' → L * s' ≤ 1 / 2 →
    ∀ {G : ℝ → ℝ} {ε a lo hi W F0 F1 m M2 e0 d1 E1 η I1 : ℝ} {F e : ℝ → ℝ},
    (∀ t, -ε < t → 0 < G t ∧ langerTau (G t) = t ∧ 0 < deriv langerTau (G t) ∧
      HasDerivAt G (deriv langerTau (G t))⁻¹ t) →
    0 < ε → (∀ t, 0 ≤ t → G t = langerTauInv t) → G 0 = xiStar → 1 / 2 < a → lam c / kappaComb * a ≤ ε →
    ContDiffOn ℝ 1 F (Ioi 0) → ContDiff ℝ 2 e → 3 ≤ W → s' * W ≤ τ1 →
    0 < m → 0 ≤ e0 → e0 ≤ 1 / 4 → 0 ≤ d1 → d1 ≤ 1 / 4 → 0 ≤ η →
    (∀ w ∈ Icc (-(1 / 2) : ℝ) W, |e w| ≤ e0 ∧ |deriv e w| ≤ d1) →
    (∀ w ∈ Icc (-(1 / 2) : ℝ) W, kappaComb * sigmaHat P c (G (lam c / kappaComb * w)) = w + e w) →
    lo ≤ G (lam c / kappaComb * (-(1 / 2))) → G (lam c / kappaComb * W) = hi →
    (∀ u ∈ Icc lo (G (lam c / kappaComb * (-(1 / 2)))), kappaComb * sigmaHat P c u ≤ 0) →
    (∀ w ∈ Icc (-(1 / 2) : ℝ) W, m ≤ deriv langerTau (G (lam c / kappaComb * w))) →
    (∀ w ∈ Icc (-(1 / 2) : ℝ) W, |deriv (deriv langerTau) (G (lam c / kappaComb * w))| ≤ M2) →
    (∀ w ∈ Icc (-(1 / 2) : ℝ) W, |F (G (lam c / kappaComb * w))| ≤ F0) →
    (∀ w ∈ Icc (-(1 / 2) : ℝ) W, |deriv F (G (lam c / kappaComb * w))| ≤ F1) →
    (∀ w ∈ Ioc 0 W, |kGfin * phiOf F G (lam c / kappaComb) w * w ^ (-(1 / 2) : ℝ) -
        Tq c (yOfX (G (lam c / kappaComb * w))) (lam c / kappaComb * (deriv langerTau (G (lam c / kappaComb * w)))⁻¹)| ≤
      η * Tq c (yOfX (G (lam c / kappaComb * w))) (lam c / kappaComb * (deriv langerTau (G (lam c / kappaComb * w)))⁻¹)) →
    (∀ Au : ℝ → ℝ, ContDiff ℝ 2 Au →
      (∀ w ∈ Ioc 0 W, Au w = UpperA5WindowCombQuad.windowCombWeight P c (langerTauInv (lam c / kappaComb * w))) →
      |I1 - airyWindowFinitePart Au (Au 0) (deriv Au 0) W| ≤ E1) →
    |I1 + (∫ u in lo..hi, F u * gfin (kappaComb * sigmaHat P c u)) - slitVacuumMain c (yOfX hi)| ≤
      E1 + (kGfin * (3 * (2 * (F0 * (lam c / kappaComb / m)) * d1 +
            (F1 * (lam c / kappaComb / m) ^ 2 + F0 * ((lam c / kappaComb) ^ 2 * M2 / m ^ 3)) * e0) * √(W - 1) +
          2 * (F0 * (lam c / kappaComb / m)) * e0 / √(W - 1)) +
        4 * (F0 * (lam c / kappaComb / m)) * kGfin * e0 * W ^ (-(3 / 2) : ℝ)) +
      (2 * (1 / (2 * π)) * (55 * L ^ 2 * s' ^ 2) + 2 * (1 / (2 * π)) * (30 * L ^ 3 * s' ^ 2) +
        2 * (1 / (2 * π)) * (15 * L ^ 3 * delta P c * s') * Real.sqrt W + η * (4 * slitBandScale c) +
        2 / 3 * ((1 / (2 * π)) * (4 * L ^ 3 * s')) * W ^ (-(3 / 2) : ℝ) +
        2 * ((1 / (2 * π)) * (15 * L ^ 3 * s' ^ 2)) * W ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨L, τ1, r0, hL, hτ1, hr0, h⟩ := core_ineq_gen
  refine ⟨L, τ1, r0, hL, hτ1, hr0, fun P c hc hδ0 hδ4 hsr s' hss' hδs' hLs G ε a lo hi W F0 F1 m M2 e0 d1 E1 η I1 F e
    hG hε hG0 hGξ ha hsa hFc he hW hsW hm he0 he0' hd1 hd1' hη heb hV hlo hhi hzero hτm hM2 hF0 hF1 hD2 hI1 => ?_⟩
  exact h P hc hδ0 hδ4 hsr s' hss' hδs' hLs (σ := sigmaHat P c) (cw := UpperA5WindowCombQuad.windowCombWeight P c)
    hG hε hG0 hGξ ha hsa hFc he hW hsW hm he0 he0' hd1 hd1' hη heb hV hlo hhi hzero hτm hM2 hF0 hF1 hD2
    (fun _ _ => rfl) hI1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPAsmCore.core_ineq_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms core_ineq_gen

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPAsmCore.core_ineq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms core_ineq

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPAsmCore
