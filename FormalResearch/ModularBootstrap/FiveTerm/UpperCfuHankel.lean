module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuProduct
public import FormalResearch.ModularBootstrap.FiveTerm.OuterS3Assembly
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuComb

/-!
# Strip hypotheses for the Region-I Hankel integral

C11 (2), `cts:regI-vdC`, line 966. The concrete comb with the regularised
envelope satisfies `SD_H` from the real axis to the upper edge. The
physical pair-width bound is the input from C11 (1).
-/

@[expose] public section

open Complex Filter Set Topology
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Hankel
open FormalResearch.ModularBootstrap.Upper.Saddle

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

open OuterStrip

/-- C11 (2), `cts:regI-vdC`, line 966. The concrete `EeExt δ * BD` meets
`SD_H` with decay rate `2π` and constant `C δ⁻¹ᐟ²`. The cutoff and
envelope constant are absolute. The sole site hypothesis is the
physical-width bound of C11 (1). -/
theorem h0Vir_edgeHankelHyp :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 10 ∧ 0 < C ∧
      ∀ (P : UpperParams) (c d : ℝ), 0 < c →
        0 < delta P.toCutoffParams c → delta P.toCutoffParams c < δ₀ →
        (∀ k : ℕ, 2 ≤ k → |epsPrime P c k| ≤ 1 / 8) →
        EdgeHankelHyp (h0Vir P c d) (2 * π) (C * (delta P.toCutoffParams c) ^ (-(1 : ℝ) / 2)) := by
  obtain ⟨δ₁, C, hδ₁, _, _, hC, hbound⟩ := norm_EeExt_strip_le
  let δ₀ := min δ₁ (1 / 20)
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ (by norm_num)
  have hsmall : δ₀ < 1 / 10 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨δ₀, C, hδ₀, hsmall, hC, fun P c d hc hpos hlt hw => ?_⟩
  let δ := delta P.toCutoffParams c
  have hδ10 : δ < 1 / 10 := hlt.trans hsmall
  have hδ4 : δ < 1 / 4 := hδ10.trans (by norm_num)
  have hη : 0 < etaDelta δ := (etaDelta_mem hpos hδ4).1
  obtain ⟨hBD, hBDbound⟩ := bd_strip (P := P) (d := d) hc hw
  have hd (b : ℂ) (hb : |b.im| ≤ 1 / 2) : DifferentiableAt ℂ (h0Vir P c d) b := by
    have hEopen : IsOpen {z : ℂ | |z.im| < 1 / 2 + etaDelta δ} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    have hBopen : IsOpen {z : ℂ | |z.im| < 7 / 8} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    have hE : |b.im| < 1 / 2 + etaDelta δ := by linarith only [hb, hη]
    exact ((differentiableOn_EeExt hpos hδ10).differentiableAt (hEopen.mem_nhds hE)).mul
      (hBD.differentiableAt (hBopen.mem_nhds (hb.trans_lt (by norm_num))))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    unfold h0Vir
    rw [EeExt_neg hpos hδ4, bd_neg]
  · intro b hb
    exact (hd b (by rw [abs_of_nonneg hb.1.le]; exact hb.2.le)).differentiableWithinAt
  · intro b hb
    exact (hd b (by rw [abs_of_nonneg hb.1]; exact hb.2)).continuousAt.continuousWithinAt
  · intro b hb₀ hb₁
    have hb : |b.im| ≤ 1 / 2 := by rwa [abs_of_nonneg hb₀]
    have hEst := hbound δ hpos (hlt.trans_le (min_le_left _ _)) b
      (show |b.im| ≤ 1 / 2 + etaDelta δ / 2 by linarith only [hb, hη])
    have hm : 0 ≤ min 1 (min ‖b - I / 2‖ ‖b + I / 2‖) := by positivity
    have hpow : (min 1 (min ‖b - I / 2‖ ‖b + I / 2‖) + δ) ^ (-(1 : ℝ) / 2) ≤
        δ ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hpos (le_add_of_nonneg_left hm) (by norm_num)
    have habs : (1 + |b.re|) ^ (-(1 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (abs_nonneg _)) (by norm_num)
    unfold h0Vir
    rw [norm_mul]
    calc
      ‖EeExt δ b‖ * ‖BD P c d b‖ ≤ ‖EeExt δ b‖ :=
        mul_le_of_le_one_right (norm_nonneg _) (hBDbound b hb)
      _ ≤ _ := hEst
      _ ≤ C * δ ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * π) * |b.re|) := by
        rw [neg_mul]
        calc
          _ ≤ C * δ ^ (-(1 : ℝ) / 2) *
              (1 * Real.exp (-(2 * π * |b.re|))) := by gcongr
          _ = _ := by rw [one_mul]

private lemma eventually_delta_pos_lt (P : CutoffParams) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∀ᶠ c : ℝ in atTop, 1 < c ∧ 0 < delta P c ∧ delta P c < δ₀ := by
  have hlim : Tendsto (fun c : ℝ => Real.log c / c) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hdelta : Tendsto (delta P) atTop (𝓝 0) := by
    convert hlim.const_mul P.Kδ using 1
    · ext c
      unfold delta
      rw [Real.rpow_neg_one, div_eq_mul_inv]
      ring
    · rw [mul_zero]
  filter_upwards [eventually_gt_atTop (1 : ℝ), hdelta.eventually (Iio_mem_nhds hδ₀)] with c hc hδ
  exact ⟨hc, mul_pos (mul_pos P.Kδ_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hc) _))
    (Real.log_pos hc), hδ⟩

/-- C11 (2), `cts:regI-vdC`. The `E1` physical pair-width clause suffices
to apply `SD_H` for the concrete comb at large charge. The decay constant
is `C δ⁻¹ᐟ²` with absolute `C`; the coefficient carries the dependence on
the regularisation. -/
theorem h0Vir_edgeHankelHyp_of_e1 (h : E1) :
    UniformEst fun _ C P c d =>
      0 < c ∧ 0 < delta P.toCutoffParams c ∧ delta P.toCutoffParams c < 1 / 10 ∧
      EdgeHankelHyp (h0Vir P c d) (2 * π) (C * (delta P.toCutoffParams c) ^ (-(1 : ℝ) / 2)) := by
  obtain ⟨δ₀, C, hδ₀, hsmall, _, hSD⟩ := h0Vir_edgeHankelHyp
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hr, fun rs hrs hsr => ?_⟩
  obtain ⟨R, hR, h⟩ := h rs hrs hsr
  refine ⟨R, hR, fun P₀ hP₀ => ?_⟩
  obtain ⟨_, _, h⟩ := h P₀ hP₀
  refine ⟨max 1 C, le_max_left _ _, fun P hP hPR D hD => ?_⟩
  obtain ⟨c₁, h⟩ := h P hP hPR D hD
  obtain ⟨c₂, hδ⟩ := eventually_atTop.mp (eventually_delta_pos_lt P.toCutoffParams hδ₀)
  refine ⟨max c₁ c₂, fun c hc d hd => ?_⟩
  obtain ⟨hcone, hδpos, hδlt⟩ := hδ c ((le_max_right _ _).trans hc)
  have hcpos : 0 < c := zero_lt_one.trans hcone
  obtain ⟨_, _, _, _, _, _, _, _, hw, _, _, _⟩ := h c ((le_max_left _ _).trans hc) d hd
  have hwidth (k : ℕ) (hk : 2 ≤ k) : |epsPrime P c k| ≤ 1 / 8 := by
    obtain ⟨_, _, hnn, hle, _⟩ := hw k hk
    rwa [abs_of_nonneg hnn]
  have hbase := hSD P c d hcpos hδpos hδlt hwidth
  refine ⟨hcpos, hδpos, hδlt.trans hsmall, hbase.even, hbase.holo, hbase.cont, ?_⟩
  intro b hb₀ hb₁
  exact (hbase.decay b hb₀ hb₁).trans (by gcongr; exact le_max_right _ _)

/-- C11 (2), `cts:regI-vdC`, line 966. The initial conjugated Hankel
representation for the concrete comb, with the `E2` residual bounds retained.
The only use of `E1` is its physical pair-width clause. -/
theorem upperCfu_hankel_of_e1_e2 (h₁ : E1) (h₂ : E2) :
    UniformEst fun _ C P c d =>
      let δ := delta P.toCutoffParams c
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (bandUpper (1 / 8)) ∧ F (I / 2) = 0 ∧
        (∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 →
          ‖F b‖ ≤ C * lam c ∧ ‖deriv F b‖ ≤ C * lam c ∧
            ‖deriv (deriv F) b‖ ≤ C * lam c) ∧
        ∀ x : ℝ, 0 < x →
          let k := 4 * π * c * x / 3
          ((-hhatProf P c d x * Real.exp (c * Lfun x) : ℝ) : ℂ) =
            (Real.sqrt (2 * c / (3 * x)) : ℝ) * Complex.exp ((π : ℂ) * I / 4) *
              ∫ v : ℝ, let b := (v : ℂ) + I / 2
                starRingEnd ℂ (EeExt δ b *
                  Complex.exp (DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b + F b) *
                  b ^ (1 / 2 : ℂ) * (1 + hankelEps ((k : ℂ) * b))) *
                Complex.exp (I * ((c * phiDual v x : ℝ) : ℂ)) := by
  obtain ⟨r₁, hr₁, h₁⟩ := h0Vir_edgeHankelHyp_of_e1 h₁
  obtain ⟨r₂, hr₂, h₂⟩ := upperCfu_comb_of_e2 h₂
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun rs hrs hsr => ?_⟩
  obtain ⟨R₁, hR₁, h₁⟩ := h₁ rs hrs (hsr.trans (min_le_left _ _))
  obtain ⟨R₂, hR₂, h₂⟩ := h₂ rs hrs (hsr.trans (min_le_right _ _))
  let R : ParamRange :=
    ⟨min R₁.ν0max R₂.ν0max, fun ν => max (R₁.Kmin ν) (R₂.Kmin ν),
      max R₁.CIlin R₂.CIlin, max R₁.n0min R₂.n0min⟩
  refine ⟨R, lt_min hR₁ hR₂, fun P₀ hP₀ => ?_⟩
  have hP₁ : R₁.ok0 P₀ := ⟨hP₀.1.trans (min_le_left _ _), (le_max_left _ _).trans hP₀.2⟩
  have hP₂ : R₂.ok0 P₀ := ⟨hP₀.1.trans (min_le_right _ _), (le_max_right _ _).trans hP₀.2⟩
  obtain ⟨_, _, h₁⟩ := h₁ P₀ hP₁
  obtain ⟨C, hC, h₂⟩ := h₂ P₀ hP₂
  refine ⟨C, hC, fun P hP hPR D hD => ?_⟩
  have hPR₁ : R₁.ok P :=
    ⟨hP ▸ hP₁, (add_le_add le_rfl (le_max_left _ _)).trans hPR.2.1,
      (le_max_left _ _).trans hPR.2.2⟩
  have hPR₂ : R₂.ok P :=
    ⟨hP ▸ hP₂, (add_le_add le_rfl (le_max_right _ _)).trans hPR.2.1,
      (le_max_right _ _).trans hPR.2.2⟩
  obtain ⟨c₁, h₁⟩ := h₁ P hP hPR₁ D hD
  obtain ⟨c₂, h₂⟩ := h₂ P hP hPR₂ D hD
  refine ⟨max c₁ c₂, fun c hc d hd => ?_⟩
  obtain ⟨hcpos, hδ, hδ10, hSD⟩ := h₁ c ((le_max_left _ _).trans hc) d hd
  have hδ4 := hδ10.trans (by norm_num : (1 : ℝ) / 10 < 1 / 4)
  obtain ⟨F, hF, hF0, hB, hFb, _⟩ := h₂ c ((le_max_right _ _).trans hc) d hd hδ hδ4
  exact ⟨F, hF, hF0, hFb, fun x hx =>
    upperCfu_hankel_of_edgeHyp hcpos hx (by positivity) hδ hδ4 hSD hB⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.h0Vir_edgeHankelHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h0Vir_edgeHankelHyp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.h0Vir_edgeHankelHyp_of_e1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h0Vir_edgeHankelHyp_of_e1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.upperCfu_hankel_of_e1_e2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_hankel_of_e1_e2

end FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
