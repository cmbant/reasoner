module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Main
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Tau
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Taper
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TipCell

/-!
# FIVE-U package E6, step S2 (tip chart): `C²` control of the Langer coordinate `τ` and of `τ̂ = τ + c⁻¹Ψ_δ(τ)`

On the window `ξ_* < x ≤ ξ_* + 1`:

* `tau_c2`: `τ = langerTau` has `τ(ξ_*) = 0`, `τ'(ξ_*) = 1`, `|τ''| ≤ B`, hence `|τ' - 1| ≤ B (x-ξ_*)` and
  `|τ - (x-ξ_*)| ≤ B (x-ξ_*)²`;
* `tauHat_tip_chart`: `τ̂` has derivatives `T1 = τ'(1 + c⁻¹Ψ'(τ))`, `T2` with `|T1 - 1| ≤ B ((x-ξ_*) + c⁻¹)`,
  `|T2| ≤ B` and `|τ̂ - τ| ≤ B/c`.  The input is `E0 (iii)` (`|Ψ'|, |Ψ''| ≤ C` uniformly on `τ > 0`), i.e. the smoothness
  of `Ψ_δ` across `τ = 0`; the crude `WJet` weights of `tauHat_jet` (`c⁻¹ r⁻²`) would only give `|T2| ≲ c^{1/3}`.

Slope normalisation (item 1 of the S2 plan): `τ̂'(ξ_*) = 1 + c⁻¹Ψ'(0)`, not `1`; this is harmless because the sums
are taken in the coordinate `τ̂` itself, never inverted (`ρ = (y - ξ_*) - τ̂` is part of the `C²` remainder).
Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped

/-- **`C²` jet of `τ` at the tip** (window `[ξ_*, ξ_*+1]`). -/
lemma tau_c2 : ∃ B : ℝ, 0 < B ∧
    (∀ x : ℝ, xiStar ≤ x → HasDerivAt langerTau (deriv langerTau x) x ∧
      HasDerivAt (deriv langerTau) (deriv (deriv langerTau) x) x) ∧
    ∀ x : ℝ, xiStar ≤ x → x ≤ xiStar + 1 →
      |deriv langerTau x| ≤ B ∧ |deriv (deriv langerTau) x| ≤ B ∧
        |deriv langerTau x - 1| ≤ B * (x - xiStar) ∧ |langerTau x - (x - xiStar)| ≤ B * (x - xiStar) ^ 2 := by
  have hxi := xiStar_pos
  have hO : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have h4 := contDiffOn_langerTau 3
  have h1 : ContDiffOn ℝ 2 (deriv langerTau) (Ioi 0) := h4.deriv_of_isOpen hO (by norm_num)
  have h2 : ContDiffOn ℝ 1 (deriv (deriv langerTau)) (Ioi 0) := h1.deriv_of_isOpen hO (by norm_num)
  have hd0 : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ langerTau x := fun x hx =>
    ((h4.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hx))
  have hsub : Icc xiStar (xiStar + 1) ⊆ Ioi 0 := fun y hy => lt_of_lt_of_le hxi hy.1
  obtain ⟨B2, hB2⟩ := (isCompact_Icc (a := xiStar) (b := xiStar + 1)).exists_bound_of_continuousOn
    (h2.continuousOn.mono hsub)
  obtain ⟨B1, hB1⟩ := (isCompact_Icc (a := xiStar) (b := xiStar + 1)).exists_bound_of_continuousOn
    (h1.continuousOn.mono hsub)
  have hB20 : 0 ≤ B2 := (norm_nonneg _).trans (hB2 xiStar ⟨le_rfl, by linarith⟩)
  have hB10 : 0 ≤ B1 := (norm_nonneg _).trans (hB1 xiStar ⟨le_rfl, by linarith⟩)
  have hD : ∀ x : ℝ, xiStar ≤ x → HasDerivAt langerTau (deriv langerTau x) x ∧
      HasDerivAt (deriv langerTau) (deriv (deriv langerTau) x) x := fun x hx =>
    ⟨(hd0 x (hxi.trans_le hx)).hasDerivAt, UpperE0.hasDerivAt_deriv_langerTau (hxi.trans_le hx)⟩
  have hd1 : deriv langerTau xiStar = 1 := hasDerivAt_langerTau_xiStar.deriv
  refine ⟨B1 + B2 + 1, by positivity, hD, fun x hx hx1 => ?_⟩
  have hmem : ∀ y ∈ Icc xiStar x, y ∈ Icc xiStar (xiStar + 1) := fun y hy => ⟨hy.1, hy.2.trans hx1⟩
  have hB2' : ∀ y ∈ Icc xiStar x, |deriv (deriv langerTau) y| ≤ B2 := fun y hy => by
    have := hB2 y (hmem y hy); rwa [Real.norm_eq_abs] at this
  have hB1' : |deriv langerTau x| ≤ B1 := by
    have := hB1 x ⟨hx, hx1⟩; rwa [Real.norm_eq_abs] at this
  have hB2x : |deriv (deriv langerTau) x| ≤ B2 := hB2' x ⟨hx, le_rfl⟩
  have hr0 : 0 ≤ x - xiStar := sub_nonneg.2 hx
  -- |τ' - 1| ≤ B2 r
  have hmvt := (convex_Icc xiStar x).norm_image_sub_le_of_norm_hasDerivWithin_le (f := deriv langerTau)
    (f' := deriv (deriv langerTau)) (C := B2)
    (fun y (hy : y ∈ Icc xiStar x) => (hD y hy.1).2.hasDerivWithinAt) (fun y (hy : y ∈ Icc xiStar x) => by simpa using hB2' y hy)
    (show xiStar ∈ Icc xiStar x from ⟨le_rfl, hx⟩) (show x ∈ Icc xiStar x from ⟨hx, le_rfl⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hd1, abs_of_nonneg hr0] at hmvt
  -- |τ - r| ≤ B2 r²
  set h : ℝ → ℝ := fun y => langerTau y - (y - xiStar) with hh
  have hhd : ∀ y ∈ Icc xiStar x, HasDerivAt h (deriv langerTau y - 1) y := fun y hy =>
    ((hD y hy.1).1.sub ((hasDerivAt_id y).sub_const xiStar)).congr_deriv (by simp)
  have hhb : ∀ y ∈ Icc xiStar x, |deriv langerTau y - 1| ≤ B2 * (x - xiStar) := by
    intro y hy
    have hmv := (convex_Icc xiStar y).norm_image_sub_le_of_norm_hasDerivWithin_le (f := deriv langerTau)
      (f' := deriv (deriv langerTau)) (C := B2)
      (fun z (hz : z ∈ Icc xiStar y) => (hD z hz.1).2.hasDerivWithinAt)
      (fun z (hz : z ∈ Icc xiStar y) => by simpa using hB2' z ⟨hz.1, hz.2.trans hy.2⟩)
      (show xiStar ∈ Icc xiStar y from ⟨le_rfl, hy.1⟩) (show y ∈ Icc xiStar y from ⟨hy.1, le_rfl⟩)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hd1, abs_of_nonneg (sub_nonneg.2 hy.1)] at hmv
    calc |deriv langerTau y - 1| ≤ B2 * (y - xiStar) := hmv
      _ ≤ B2 * (x - xiStar) := mul_le_mul_of_nonneg_left (by linarith [hy.2]) hB20
  have hmvt2 := (convex_Icc xiStar x).norm_image_sub_le_of_norm_hasDerivWithin_le (f := h)
    (f' := fun y => deriv langerTau y - 1) (C := B2 * (x - xiStar))
    (fun y (hy : y ∈ Icc xiStar x) => (hhd y hy).hasDerivWithinAt) (fun y (hy : y ∈ Icc xiStar x) => by simpa using hhb y hy)
    (show xiStar ∈ Icc xiStar x from ⟨le_rfl, hx⟩) (show x ∈ Icc xiStar x from ⟨hx, le_rfl⟩)
  simp only [hh, langerTau_xiStar, sub_self, sub_zero, Real.norm_eq_abs, abs_of_nonneg hr0] at hmvt2
  refine ⟨?_, hB2x.trans (by linarith), ?_, ?_⟩
  · have : |deriv langerTau x| ≤ |deriv langerTau x - 1| + 1 := by
      have := abs_sub_abs_le_abs_sub (deriv langerTau x) 1
      simp only [abs_one] at this; linarith
    have hr1 : x - xiStar ≤ 1 := by linarith
    nlinarith only [this, hmvt, hr0, hB20, hr1, hB10]
  · have hr1 : B2 * (x - xiStar) ≤ (B1 + B2 + 1) * (x - xiStar) :=
      mul_le_mul_of_nonneg_right (by linarith) hr0
    linarith only [hmvt, hr1]
  · have hr1 : B2 * (x - xiStar) * (x - xiStar) ≤ (B1 + B2 + 1) * (x - xiStar) ^ 2 := by
      have : B2 * (x - xiStar) * (x - xiStar) = B2 * (x - xiStar) ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith only [hmvt2, hr1]

/-- **`C²` jet of `τ̂^{(D)}` at the tip** (window `(ξ_*, ξ_*+1]`), from `E0Of D (iii)`. -/
lemma tauHatOf_tip_chart (D : OuterStrip.OuterTipDatum) (P : CutoffParams) :
    ∃ B c1 : ℝ, 0 < B ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      ∃ T1 T2 : ℝ → ℝ, ∀ x : ℝ, xiStar < x → x ≤ xiStar + 1 →
        HasDerivAt (UpperE1.tauHatOf D P c) (T1 x) x ∧ HasDerivAt T1 (T2 x) x ∧
        |T1 x - 1| ≤ B * ((x - xiStar) + c⁻¹) ∧ |T2 x| ≤ B ∧
        |UpperE1.tauHatOf D P c x - langerTau x| ≤ B * c⁻¹ := by
  obtain ⟨Bt, hBt, hD, hb⟩ := tau_c2
  obtain ⟨-, τ0, C, hτ0, hC, hE⟩ := UpperE0.e0Of D
  have hKd := P.Kδ_pos
  set B : ℝ := Bt * (1 + C) + Bt * Bt * C + Bt + C + 1 with hB
  have hBpos : 0 < B := by positivity
  have hB1 : Bt ≤ B := by nlinarith only [hB, mul_nonneg hBt.le hC.le, mul_nonneg (mul_nonneg hBt.le hBt.le) hC.le, hC]
  have hB2 : Bt * C ≤ B := by nlinarith only [hB, mul_nonneg hBt.le hC.le, mul_nonneg (mul_nonneg hBt.le hBt.le) hC.le, hC, hBt]
  have hB3 : Bt * (1 + C) + Bt * Bt * C ≤ B := by nlinarith only [hB, hC, hBt]
  have hB4 : C ≤ B := by nlinarith only [hB, mul_nonneg hBt.le hC.le, mul_nonneg (mul_nonneg hBt.le hBt.le) hC.le, hBt]
  refine ⟨B, (16 * P.Kδ) ^ 2 + 1, hBpos,
    by nlinarith [sq_nonneg (16 * P.Kδ)], fun c hc => ?_⟩
  have hc1 : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := UpperE1.delta_pos P hc1
  have hδ1 := UpperE1.delta_lt_quarter P hc
  set δ := delta P c with hδ
  have hci : 0 < c⁻¹ := inv_pos.mpr hc0
  refine ⟨fun y => deriv langerTau y * (1 + c⁻¹ * UpperE0.Psi1Of D.toOuterStripDatum δ (langerTau y)),
    fun y => deriv (deriv langerTau) y * (1 + c⁻¹ * UpperE0.Psi1Of D.toOuterStripDatum δ (langerTau y)) +
      deriv langerTau y * (c⁻¹ * (UpperE0.Psi2Of D.toOuterStripDatum δ (langerTau y) * deriv langerTau y)), fun x hx hx1 => ?_⟩
  have hτ : 0 < langerTau x := langerTau_pos_of_gt hx
  obtain ⟨hdτ, hdτ2⟩ := hD x hx.le
  obtain ⟨hp1, hp2⟩ := UpperE0.psiDeltaOf_hasDerivAt D δ hτ
  have hc1' := hp1.comp x hdτ
  have hc2' := hp2.comp x hdτ
  have hψb := (hE δ hδ0 hδ1).2 (langerTau x) hτ
  rw [UpperE0.deriv_psiDeltaOf_eq D hτ, UpperE0.deriv2_psiDeltaOf_eq D hτ] at hψb
  obtain ⟨hψ0, hψ1, hψ2⟩ := hψb
  have hpow : ∀ q : ℝ, q ≤ 0 → (1 + langerTau x) ^ q ≤ 1 := fun q hq =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hq
  have hP0 : |UpperE0.psiDeltaOf D δ (langerTau x)| ≤ C := by
    have := hpow (-(1 / 2)) (by norm_num)
    nlinarith only [hψ0, this, hC]
  have hP1 : |UpperE0.Psi1Of D.toOuterStripDatum δ (langerTau x)| ≤ C := by
    have := hpow (-(3 / 2)) (by norm_num)
    nlinarith only [hψ1, this, hC]
  have hP2 : |UpperE0.Psi2Of D.toOuterStripDatum δ (langerTau x)| ≤ C := by
    have := hpow (-(5 / 2)) (by norm_num)
    nlinarith only [hψ2, this, hC]
  obtain ⟨b1, b2, b3, b4⟩ := hb x hx.le hx1
  have hr0 : 0 < x - xiStar := sub_pos.mpr hx
  have hτ' : deriv langerTau x * (1 + c⁻¹ * UpperE0.Psi1Of D.toOuterStripDatum δ (langerTau x)) - 1 =
      (deriv langerTau x - 1) + deriv langerTau x * (c⁻¹ * UpperE0.Psi1Of D.toOuterStripDatum δ (langerTau x)) := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : HasDerivAt (fun y => langerTau y + c⁻¹ * UpperE0.psiDeltaOf D δ (langerTau y))
        (deriv langerTau x + c⁻¹ * (UpperE0.Psi1Of D.toOuterStripDatum δ (langerTau x) * deriv langerTau x)) x :=
      hdτ.add (hc1'.const_mul c⁻¹)
    exact this.congr_deriv (by ring)
  · have h2 := hdτ2.mul ((hc2'.const_mul c⁻¹).const_add 1)
    exact h2.congr_deriv (by simp only [Function.comp_apply])
  · have hci1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1.le
    rw [hτ']
    have e1 : |deriv langerTau x * (c⁻¹ * UpperE0.Psi1Of D.toOuterStripDatum δ (langerTau x))| ≤ Bt * (c⁻¹ * C) := by
      rw [abs_mul, abs_mul, abs_of_pos hci]
      exact mul_le_mul b1 (mul_le_mul_of_nonneg_left hP1 hci.le) (by positivity) hBt.le
    have e2 := abs_add_le (deriv langerTau x - 1) (deriv langerTau x * (c⁻¹ * UpperE0.Psi1Of D.toOuterStripDatum δ (langerTau x)))
    have h4 : 0 ≤ Bt * C := by positivity
    nlinarith only [e1, e2, b3, mul_le_mul_of_nonneg_right hB1 hr0.le, mul_le_mul_of_nonneg_right hB2 hci.le]
  · have hci1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1.le
    have e1 : |deriv (deriv langerTau) x * (1 + c⁻¹ * UpperE0.Psi1Of D.toOuterStripDatum δ (langerTau x))| ≤ Bt * (1 + C) := by
      rw [abs_mul]
      have : |1 + c⁻¹ * UpperE0.Psi1Of D.toOuterStripDatum δ (langerTau x)| ≤ 1 + C := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_one, abs_mul, abs_of_pos hci]
        nlinarith only [hP1, hci1, hci, hC]
      exact mul_le_mul b2 this (abs_nonneg _) hBt.le
    have e2 : |deriv langerTau x * (c⁻¹ * (UpperE0.Psi2Of D.toOuterStripDatum δ (langerTau x) * deriv langerTau x))| ≤
        Bt * Bt * C := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hci]
      have h5 : |UpperE0.Psi2Of D.toOuterStripDatum δ (langerTau x)| * |deriv langerTau x| ≤ C * Bt :=
        mul_le_mul hP2 b1 (abs_nonneg _) hC.le
      calc |deriv langerTau x| * (c⁻¹ * (|UpperE0.Psi2Of D.toOuterStripDatum δ (langerTau x)| * |deriv langerTau x|))
          ≤ Bt * (1 * (C * Bt)) :=
            mul_le_mul b1 (mul_le_mul hci1 h5 (by positivity) zero_le_one) (by positivity) hBt.le
        _ = Bt * Bt * C := by ring
    have e3 := abs_add_le (deriv (deriv langerTau) x * (1 + c⁻¹ * UpperE0.Psi1Of D.toOuterStripDatum δ (langerTau x)))
      (deriv langerTau x * (c⁻¹ * (UpperE0.Psi2Of D.toOuterStripDatum δ (langerTau x) * deriv langerTau x)))
    linarith only [e1, e2, e3, hB3]
  · unfold UpperE1.tauHatOf
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hci]
    nlinarith only [hP0, mul_le_mul_of_nonneg_left hP0 hci.le, mul_le_mul_of_nonneg_right hB4 hci.le]

/-- **`C²` jet of `τ̂` at the tip** (window `(ξ_*, ξ_*+1]`), from `E0 (iii)`. -/
lemma tauHat_tip_chart (P : CutoffParams) : ∃ B c1 : ℝ, 0 < B ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∃ T1 T2 : ℝ → ℝ, ∀ x : ℝ, xiStar < x → x ≤ xiStar + 1 →
      HasDerivAt (tauHat P c) (T1 x) x ∧ HasDerivAt T1 (T2 x) x ∧
      |T1 x - 1| ≤ B * ((x - xiStar) + c⁻¹) ∧ |T2 x| ≤ B ∧ |tauHat P c x - langerTau x| ≤ B * c⁻¹ := by
  obtain ⟨B, c1, hB, hc1, h⟩ := tauHatOf_tip_chart OuterStrip.virasoroOuterTipDatum P
  refine ⟨B, c1, hB, hc1, fun c hc => ?_⟩
  obtain ⟨T1, T2, hT⟩ := h c hc
  refine ⟨T1, T2, fun x hx hx1 => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hT x hx hx1
  have hev : UpperE1.tauHatOf OuterStrip.virasoroOuterTipDatum P c =ᶠ[𝓝 x] tauHat P c := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact UpperE1.tauHatOf_virasoro P c hy.le
  rw [UpperE1.tauHatOf_virasoro P c hx.le] at h5
  exact ⟨h1.congr_of_eventuallyEq hev.symm, h2, h3, h4, h5⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.tau_c2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tau_c2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.tauHat_tip_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_tip_chart

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
