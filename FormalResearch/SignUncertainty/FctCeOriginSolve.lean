module

public import FormalResearch.SignUncertainty.FctCeAssemblySplit
public import FormalResearch.SignUncertainty.FctCeOriginG1

/-!
# `CeOriginPart` from the `d = 0` defect estimates (component (E), origin matching)

The origin part `CeOriginPart χ` of `fct:ce-band` reduces, through the affine solve `ceOrigin_unique_solve` and the
proved `g₁`-slope `ceWg1_origin_slope`, to two estimates for the multiplier `W̃⁰ = ceWnegh .. 0` at `d = 0` (the
paper's `(h_c(0) - ĥ_c(0))|_{d=0} ∈ [½, C] c^{-13/12}` and the vacuum `ĥ_c(0) = -(W̃⁰ 0).re ≥ η c^{-1/3}`):

* `CeOriginDefect χ` (proved as `ceOriginDefect`, `FctCeOriginAssemble`): `0 ≤ (W̃⁰ 0).re - (W̃⁰ 1).re ≤ C c^{-13/12}` and `(W̃⁰ 0).re ≤ -η c^{-1/3}`, for
  `K_3` above a threshold (the paper's "`K_3` large after `K_4, K_1`");
* `ceOriginPart_of_defect`: `CeOriginDefect χ → CeOriginPart χ` (proved; `K_d = 2C/k + 1`, `d = A/s`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
  FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- **The `d = 0` defect and vacuum estimates of the origin matching** (`fct:ce-band`; proved as `ceOriginDefect`): for `K_3 ≥ 0`
above a threshold there are `C`, `η > 0` and, for large `c`, with `W̃⁰ = ceWnegh .. d = 0`,
`0 ≤ (W̃⁰ 0).re - (W̃⁰ 1).re ≤ C c^{-13/12}` (`h_c(0) - ĥ_c(0)` at `d = 0`) and `(W̃⁰ 0).re ≤ -η c^{-1/3}`
(`ĥ_c(0) ≥ η c^{-1/3}`). -/
def CeOriginDefect (χ : ℝ → ℝ) : Prop :=
  ∃ K4h : ℝ, 1 ≤ K4h ∧ ∀ {K4 : ℝ}, K4h ≤ K4 → ∀ h : FctWarpSolveStmtK .ce K4,
    ∃ Kflh : ℝ, 0 < Kflh ∧ ∀ {Kfl : ℝ}, Kflh ≤ Kfl → ∃ K0h K1h : ℝ, ∀ {K0 K1 : ℝ}, K0h ≤ K0 → K1h ≤ K1 →
      ∀ K2 : ℝ, 0 ≤ K2 → ∃ K3h : ℝ, ∀ {K3 : ℝ}, K3h ≤ K3 → 0 ≤ K3 →
        ∃ C η : ℝ, 0 < η ∧ ∃ c₀ : ℝ, ∀ {c : ℝ}, c₀ ≤ c →
          0 ≤ (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 0 0).re -
              (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 0 1).re ∧
          (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 0 0).re -
              (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 0 1).re ≤
            C * c ^ (-(13 / 12 : ℝ)) ∧
          (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 0 0).re ≤
            -η * c ^ (-(1 / 3 : ℝ))

/-- **Origin matching from the `d = 0` defect estimates** (`fct:ce-band`, "Origin matching"; proved): `d = A/s` with
`s ≥ k/2` the `g₁`-slope, `K_d = 2C/k + 1`; `(W̃ 0).re ≤ (W̃⁰ 0).re < 0` since `d ≥ 0` and `(W̃_{g₁} 0).re > 0`. -/
theorem ceOriginPart_of_defect {χ : ℝ → ℝ} (hD : CeOriginDefect χ) : CeOriginPart χ := by
  obtain ⟨c₁, hc₁⟩ := ceWg1_origin_slope
  obtain ⟨K4h, hK4h, hD⟩ := hD
  refine ⟨K4h, hK4h, fun {K4} hK4 h => ?_⟩
  obtain ⟨Kflh, hKflh, hD1⟩ := hD hK4 h
  refine ⟨Kflh, hKflh, fun {Kfl} hKfl => ?_⟩
  obtain ⟨K0h, K1h, hD2⟩ := hD1 hKfl
  refine ⟨K0h, K1h, fun {K0 K1} hK0 hK1 K2 hK2 => ?_⟩
  obtain ⟨K3h, hD3⟩ := hD2 hK0 hK1 K2 hK2
  refine ⟨K3h, fun {K3} hK3 hK3' => ?_⟩
  obtain ⟨C, η, hη, c₂, hD4⟩ := hD3 hK3 hK3'
  refine ⟨2 * |C| / ceK + 1, by have := ceK_pos; positivity, max (max c₁ c₂) 1, fun {c} hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hc
  have hc0 : 0 < c := by linarith
  obtain ⟨hs, hg0, hgpos⟩ := hc₁ hc1 (-1)
  obtain ⟨hA0, hAC, hv⟩ := hD4 hc2
  have hk := ceK_pos
  set Wg1 := ctWg1K .ce (-1)
  set Bn := cePhysBump χ h c K1
  set Bh := ceHhatBump χ h K1 K3 c
  set s := (Wg1 c 0).re - (Wg1 c 1).re with hsdef
  have hspos : 0 < s := by linarith
  set A := (ceWnegh h Wg1 Bn Bh c Kfl K0 K2 0 0).re - (ceWnegh h Wg1 Bn Bh c Kfl K0 K2 0 1).re with hA
  have hp : (0 : ℝ) < c ^ (-(13 / 12 : ℝ)) := by positivity
  set hi : ℝ := 2 * |C| / ceK * c ^ (-(13 / 12 : ℝ)) with hhi
  have hCle : C * c ^ (-(13 / 12 : ℝ)) ≤ |C| * c ^ (-(13 / 12 : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) hp.le
  have hAhi : A ≤ hi * s := by
    have h1 : hi * (ceK / 2) = |C| * c ^ (-(13 / 12 : ℝ)) := by
      rw [hhi]; field_simp
    have h2 : hi * (ceK / 2) ≤ hi * s :=
      mul_le_mul_of_nonneg_left hs (by rw [hhi]; positivity)
    linarith
  obtain ⟨d, ⟨hd0, hdhi⟩, hdeq⟩ := (ceOrigin_unique_solve h Wg1 Bn Bh c Kfl K0 K2 0 hi hspos
    (by rw [zero_mul]; exact hA0) hAhi).exists
  refine ⟨d, hd0, ?_, hdeq, ?_⟩
  · refine hdhi.trans ?_
    rw [hhi]
    have : 2 * |C| / ceK ≤ 2 * |C| / ceK + 1 := by linarith
    exact mul_le_mul_of_nonneg_right this hp.le
  · rw [ceWnegh_affine h Wg1 Bn Bh c Kfl K0 K2 d 0]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have : 0 < η * c ^ (-(1 / 3 : ℝ)) := by positivity
    nlinarith [mul_nonneg hd0 hgpos.le]

/-- info: 'FormalResearch.SignUncertainty.ceOriginPart_of_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ceOriginPart_of_defect

end FormalResearch.SignUncertainty
