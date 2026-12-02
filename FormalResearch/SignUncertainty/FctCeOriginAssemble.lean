/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctCeOriginSolve
public import FormalResearch.SignUncertainty.FctCeOriginBump
public import FormalResearch.SignUncertainty.FctCeOriginWarp
public import FormalResearch.SignUncertainty.FctCeOriginEdge
public import FormalResearch.SignUncertainty.FctCeOriginMass
public import FormalResearch.SignUncertainty.FctCeOriginHatMass
public import FormalResearch.SignUncertainty.FctCeOriginFloor

/-!
# Assembly of `CeOriginDefect` (component (E), origin matching, item (e))

`ceOriginDefect : IsCutoff χ → CeOriginDefect χ` and so `ceOriginPart χ : CeOriginPart χ`:
the `d = 0` defect `A = (W̃⁰ 0).re - (W̃⁰ 1).re` of `ceWnegh` is, exactly,
`A = -(W̃^{warp} 1).re + (K₀ + K₂) c^{-4/3}((W_fl 0).re - (W_fl 1).re) + c^{-1/3}(∫B_{-h} + ∫B_ĥ) - (edge terms)`, with
`-(W̃^{warp} 1).re = |C_Ai| (π²/4) c^{-1/3}` (`ctWwarpK_ce_one_value`, `C_Ai < 0`), `∫B_{-h} = -(π/2)α_osc + (M₁K₁ ± C₀) c^{-3/4}`
(`ceNeghMass`), `∫B_ĥ = (π/2)α_osc - (π²/4)|C_Ai| + (M₃K₃ ± C₀'(1+|K₁|)) c^{-3/4}` (`ceHhatMass`): the leading terms cancel exactly
and `A = c^{-13/12}(M₁K₁ + M₃K₃ ± C)` + the `O(c^{-4/3})` floor terms and the `O(c^{-N})` edge terms (`ceBump_edges_small`,
`ctWflMain_norm_le`).  `K₃` large after `K₄, K₁, K₀, K₂` gives `0 ≤ A ≤ C c^{-13/12}`; the vacuum value is
`(W̃⁰ 0).re = c^{-1/3}∫B_{-h} + O(c^{-4/3}) ≤ -(π/4)α_osc c^{-1/3}`.  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctSym
  FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

lemma uctCAi_neg' : uctCAi < 0 := by
  unfold uctCAi
  have h1 : (0 : ℝ) < (2 : ℝ) ^ (5 / 3 : ℝ) := by positivity
  have h2 : 0 < Real.sqrt π * ceCs ^ (5 / 2 : ℝ) := by
    have := ceCs_pos
    positivity
  exact div_neg_of_neg_of_pos (by linarith) h2

/-- The origin value of `W̃⁰ = ceWnegh .. d = 0` at `ζ = 0` (real part). -/
lemma ceWnegh_zero_origin_re {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) (Wg1 : ℝ → ℂ → ℂ) (B_negh B_hat : ℝ → ℝ)
    (c Kfl K0 K2 : ℝ) :
    (ceWnegh h Wg1 B_negh B_hat c Kfl K0 K2 0 0).re =
      K0 * c ^ (-(4 / 3 : ℝ)) * (ctWflMain Kfl c 0).re - K2 * c ^ (-(4 / 3 : ℝ)) * (ctWflMain Kfl c 1).re +
        (bumpDW c B_negh 0).re - (bumpDW c B_hat 1).re := by
  unfold ceWnegh ctWflRefl
  simp only [ctWwarpK_ce_zero, sub_zero, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, zero_sub]
  norm_num

/-- **The `d = 0` defect and vacuum estimates of the origin matching** (`fct:ce-band`; proved): see the module docstring. -/
theorem ceOriginDefect {χ : ℝ → ℝ} (hχ : IsCutoff χ) : CeOriginDefect χ := by
  refine ⟨1, le_rfl, fun {K4} hK4 h => ?_⟩
  obtain ⟨c1, C1, C0, hc1, hNeg⟩ := ceNeghMass hχ hK4 h
  obtain ⟨c3, C3, C0', c0', hc3, hC3, hC0', hc0'1, hHat⟩ := ceHhatMass hχ hK4 h
  obtain ⟨Cw, hCw, hW⟩ := ctWflMain_norm_le
  obtain ⟨cwarp, hcwarp0, hwarp⟩ := ctWwarpK_ce_one_value hK4 h
  refine ⟨1, one_pos, fun {Kfl} hKfl => ⟨0, 0, fun {K0 K1} hK0 hK1 K2 hK2 => ?_⟩⟩
  obtain ⟨cneg, hNeg1⟩ := hNeg K1 hK1
  have hKfl0 : 0 ≤ Kfl := by linarith
  refine ⟨(C0 + C0' * (1 + K1) + 2 * (K0 + K2) * Cw + 2) / c3, fun {K3} hK3 hK3' => ?_⟩
  obtain ⟨E, cE, hE⟩ := ceBump_edges_small hχ hK4 h hK1 K3 2
  have hα := uctAlphaOsc_pos
  have hη : 0 < π / 4 * uctAlphaOsc := by positivity
  refine ⟨C1 * K1 + C0 + C3 * K3 + C0' * (1 + K1) + 2 * (K0 + K2) * Cw + 2, π / 4 * uctAlphaOsc, hη, ?_⟩
  have tt : ∀ {p : ℝ}, 0 < p → Tendsto (fun c : ℝ => c ^ (-p)) atTop (nhds 0) := fun hp => tendsto_rpow_neg_atTop hp
  have hev1 : ∀ᶠ c : ℝ in atTop, |E| * c ^ (-(11 / 12 : ℝ)) < 1 := by
    have := (tt (show (0 : ℝ) < 11 / 12 by norm_num)).const_mul |E|
    rw [mul_zero] at this
    exact this.eventually (Iio_mem_nhds one_pos)
  have hev2 : ∀ᶠ c : ℝ in atTop, (K0 + K2) * Cw * c ^ (-(1 : ℝ)) + (C1 * K1 + C0) * c ^ (-(3 / 4 : ℝ)) +
      |E| * c ^ (-(5 / 3 : ℝ)) < π / 4 * uctAlphaOsc := by
    have h1 := (tt (show (0 : ℝ) < 1 by norm_num)).const_mul ((K0 + K2) * Cw)
    have h2 := (tt (show (0 : ℝ) < 3 / 4 by norm_num)).const_mul (C1 * K1 + C0)
    have h3 := (tt (show (0 : ℝ) < 5 / 3 by norm_num)).const_mul |E|
    have := (h1.add h2).add h3
    rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero] at this
    exact this.eventually (Iio_mem_nhds hη)
  obtain ⟨c₀, hc₀⟩ := Filter.eventually_atTop.mp
    ((((((((eventually_ge_atTop (1 : ℝ)).and (eventually_ge_atTop cwarp)).and (eventually_ge_atTop cneg)).and
      (eventually_ge_atTop c0')).and (eventually_ge_atTop cE)).and hev1).and hev2))
  refine ⟨c₀, fun {c} hc => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨hc1', hcw⟩, hcn⟩, hch⟩, hce⟩, hE1⟩, hE2⟩ := hc₀ c hc
  have hc0 : 0 < c := by linarith
  have hr0 : 0 ≤ c ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hc0.le _
  have hq0 : 0 ≤ c ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg hc0.le _
  have hs40 : 0 ≤ c ^ (-(4 / 3 : ℝ)) := Real.rpow_nonneg hc0.le _
  have hw0 : 0 ≤ c ^ (-(13 / 12 : ℝ)) := Real.rpow_nonneg hc0.le _
  have hrq : c ^ (-(1 / 3 : ℝ)) * c ^ (-(3 / 4 : ℝ)) = c ^ (-(13 / 12 : ℝ)) := by
    rw [← Real.rpow_add hc0]; norm_num
  have hs4' : c ^ (-(4 / 3 : ℝ)) = c ^ (-(1 / 3 : ℝ)) * c ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add hc0]; norm_num
  have he2' : c ^ (-(2 : ℝ)) = c ^ (-(1 / 3 : ℝ)) * c ^ (-(5 / 3 : ℝ)) := by
    rw [← Real.rpow_add hc0]; norm_num
  have hs4w : c ^ (-(4 / 3 : ℝ)) ≤ c ^ (-(13 / 12 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hc1' (by norm_num)
  have hE2w : E * c ^ (-(2 : ℝ)) ≤ c ^ (-(13 / 12 : ℝ)) := by
    have e : c ^ (-(2 : ℝ)) = c ^ (-(13 / 12 : ℝ)) * c ^ (-(11 / 12 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    have hp : 0 ≤ c ^ (-(11 / 12 : ℝ)) := Real.rpow_nonneg hc0.le _
    calc E * c ^ (-(2 : ℝ)) ≤ |E| * c ^ (-(2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self E) (Real.rpow_nonneg hc0.le _)
      _ = c ^ (-(13 / 12 : ℝ)) * (|E| * c ^ (-(11 / 12 : ℝ))) := by rw [e]; ring
      _ ≤ c ^ (-(13 / 12 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hE1.le hw0
      _ = _ := mul_one _
  obtain ⟨hedge1, hedge2⟩ := hE c hce
  have hK1' : |K1| = K1 := abs_of_nonneg hK1
  obtain ⟨hn1, hn2⟩ := hNeg1 c hcn
  obtain ⟨hh1, hh2⟩ := hHat hK3' (show c0' ≤ c from hch)
  rw [hK1'] at hh1 hh2
  have hCfl : stripCfl .ce = -(π / 2) * uctAlphaOsc := rfl
  rw [hCfl] at hn1 hn2
  have hwarp1 := hwarp (show cwarp ≤ c from hcw)
  have hf0 : |(ctWflMain Kfl c 0).re| ≤ Cw := (Complex.abs_re_le_norm _).trans (hW hKfl0 hc0 (by simp))
  have hf1 : |(ctWflMain Kfl c 1).re| ≤ Cw := (Complex.abs_re_le_norm _).trans (hW hKfl0 hc0 (by simp))
  have hCneg := uctCAi_neg'
  have hCabs : |uctCAi| = -uctCAi := abs_of_neg hCneg
  have hz := bumpDW_zero_re c (cePhysBump χ h c K1)
  have hz' := bumpDW_zero_re c (ceHhatBump χ h K1 K3 c)
  have hA := ceWnegh_zero_defect h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2
  have hV0 := ceWnegh_zero_origin_re h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2
  rw [hCabs] at hh1 hh2
  rw [hA, hV0, hwarp1, hz, hz']
  simp only [Complex.ofReal_re]
  -- abbreviations
  have hu53 : 0 ≤ c ^ (-(5 / 3 : ℝ)) := Real.rpow_nonneg hc0.le _
  generalize c ^ (-(1 / 3 : ℝ)) = r at *
  generalize c ^ (-(3 / 4 : ℝ)) = q at *
  generalize c ^ (-(4 / 3 : ℝ)) = s4 at *
  generalize c ^ (-(13 / 12 : ℝ)) = w at *
  generalize c ^ (-(2 : ℝ)) = e2 at *
  generalize c ^ (-(1 : ℝ)) = u1 at *
  generalize c ^ (-(5 / 3 : ℝ)) = u53 at *
  generalize ∫ x, cePhysBump χ h c K1 x = Jn at *
  generalize ∫ x, ceHhatBump χ h K1 K3 c x = Jh at *
  generalize (bumpDW c (cePhysBump χ h c K1) 1).re = en at *
  generalize (bumpDW c (ceHhatBump χ h K1 K3 c) 1).re = eh at *
  generalize (ctWflMain Kfl c 0).re = f0 at *
  generalize (ctWflMain Kfl c 1).re = f1 at *
  subst hs4' he2'
  have rq : ∀ a : ℝ, r * (a * q) = a * w := fun a => by rw [← hrq]; ring
  have hK3b : C0 + C0' * (1 + K1) + 2 * (K0 + K2) * Cw + 2 ≤ c3 * K3 := by
    have := (div_le_iff₀ hc3).mp hK3
    linarith
  have hk : 0 ≤ (K0 + K2) * (r * u1) := mul_nonneg (by linarith) hs40
  have hd1 : -(2 * Cw) ≤ f0 - f1 := by linarith [(abs_le.mp hf0).1, (abs_le.mp hf1).2]
  have hd2 : f0 - f1 ≤ 2 * Cw := by linarith [(abs_le.mp hf0).2, (abs_le.mp hf1).1]
  have G1 := mul_le_mul_of_nonneg_left hd1 hk
  have G2 := mul_le_mul_of_nonneg_left hd2 hk
  have G3 := mul_le_mul_of_nonneg_left hs4w (show 0 ≤ (K0 + K2) * (2 * Cw) by positivity)
  have P1 := mul_le_mul_of_nonneg_left hn1 hr0
  have P1' := mul_le_mul_of_nonneg_left hn2 hr0
  have P2 := mul_le_mul_of_nonneg_left hh1 hr0
  have P2' := mul_le_mul_of_nonneg_left hh2 hr0
  rw [mul_add r, rq] at P1 P1' P2 P2'
  obtain ⟨ben1, ben2⟩ := abs_le.mp hedge1
  obtain ⟨beh1, beh2⟩ := abs_le.mp hedge2
  have W1 := mul_nonneg hw0 (sub_nonneg.mpr hK3b)
  have W2 := mul_nonneg hw0 (mul_nonneg hc1.le hK1)
  have hK0' : 0 ≤ K0 := hK0
  have V1 := mul_le_mul_of_nonneg_left ((le_abs_self f0).trans hf0) (mul_nonneg hK0' hs40)
  have V2 := mul_le_mul_of_nonneg_left ((neg_le_abs f1).trans hf1) (mul_nonneg hK2 hs40)
  have hH := mul_le_mul_of_nonneg_left hE2.le hr0
  have T3 := rq (C1 * K1 + C0)
  have hEe : E * (r * u53) ≤ |E| * (r * u53) := by
    have : 0 ≤ r * u53 := mul_nonneg hr0 hu53
    exact mul_le_mul_of_nonneg_right (le_abs_self E) this
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith

/-- info: 'FormalResearch.SignUncertainty.ceOriginDefect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ceOriginDefect

/-- **Origin matching of `fct:ce-band`** (proved): `CeOriginPart χ` for every cutoff `χ`. -/
theorem ceOriginPart {χ : ℝ → ℝ} (hχ : IsCutoff χ) : CeOriginPart χ :=
  ceOriginPart_of_defect (ceOriginDefect hχ)

/-- info: 'FormalResearch.SignUncertainty.ceOriginPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ceOriginPart

end FormalResearch.SignUncertainty
