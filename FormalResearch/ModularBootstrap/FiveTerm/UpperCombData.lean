module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuHankel
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuCombHermitian

/-!
# The comb remainder `F = Φ̃` of the amplitude: holomorphy, edge reality, Hermitian symmetry, size (C11 (2), line 966)

The function `F` entering `upperAmp` (`upperCfu_hankel_of_e1_e2`) is exactly the `E2` remainder
`Φ̃ = L - c'Φ_0 - ΔΦ_δ - (iπ - (3/2) φ_{ξ_*})`: the constants `iπ` and `-c'Φ_0` are *not* part of it
(`BD = -exp(c'Φ_0 + ΔΦ_δ - (3/2) φ_{ξ_*} + F)` on the band, so the linear phase `c'Φ_0` and `-(3/2)φ_{ξ_*}` are in the
explicit factors of `upperAmp`).  This module exports the four properties of this `F` that the amplitude split and the
`B0ev` clause need, in one statement: holomorphy on `{|Im b - 1/2| < 1/8}` with `F(i/2) = 0`, the size bounds
`‖F‖, ‖F'‖, ‖F''‖ ≤ C λ` on `|Im b - 1/2| ≤ 1/16`, `Re F = 0` on the edge `E_+` (`E2`), and the Hermitian symmetry
`F(-b̄) = conj F(b)` (`Phit_neg_conj`).
-/

@[expose] public section

open Complex Filter Set Topology Metric MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Saddle

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

open OuterStrip

local notation "N" => bandUpper (1 / 8)

private lemma comb_band_open : IsOpen N :=
  isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const

private lemma comb_band_preconnected : IsPreconnected N := by
  have h : N = {z : ℂ | (3 / 8 : ℝ) < z.im} ∩ {z : ℂ | z.im < 5 / 8} := by
    ext b
    simp only [bandUpper, mem_ofPred_eq, mem_inter_iff, abs_lt]
    constructor <;> intro hb <;> constructor <;> linarith only [hb.1, hb.2]
  rw [h]
  exact ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)).isPreconnected

private lemma comb_band_sub_mid : N ⊆ combNMid := by
  intro b hb
  exact lt_trans hb (by norm_num : (1 / 8 : ℝ) < 17 / 64)

private lemma comb_band_sub_strip : N ⊆ imStrip := fun _ hb =>
  band_sub_strip (lt_trans hb (by norm_num : (1 / 8 : ℝ) < 1 / 4))

private lemma comb_phiY_eq_phiZeta {y : ℝ} (hy : 0 < y) :
    Set.EqOn (phiY y) (phiZeta (y : ℂ)) N := by
  have h₁ (b : ℂ) (hb : b ∈ N) := hasDerivAt_phiY (y := y) (comb_band_sub_strip hb)
  have hy' : (y : ℂ) ∈ combZOpen := by
    constructor
    · change (-1 / 4 : ℝ) < y
      linarith only [hy]
    · simp
  have h₂ (b : ℂ) (hb : b ∈ N) := hasDerivAt_phiZeta_b
    (combNMid_subset_combNOpen (comb_band_sub_mid hb)) hy'
  have hb0 : Complex.I / 2 ∈ N := by
    change |(Complex.I / 2).im - 1 / 2| < 1 / 8
    norm_num
  refine comb_band_open.eqOn_of_deriv_eq comb_band_preconnected
    (fun b hb => (h₁ b hb).differentiableAt.differentiableWithinAt)
    (fun b hb => (h₂ b hb).differentiableAt.differentiableWithinAt) ?_ hb0 ?_
  · intro b hb
    rw [(h₁ b hb).deriv, (h₂ b hb).deriv]
    unfold phiYDeriv sinhKernel
    ring
  · rw [phiZeta_half_I]
    simp [phiY]

/-- `Φ_0` is holomorphic on the band `|Im b - 1/2| < 1/8`. -/
lemma differentiableOn_Phi0_band : DifferentiableOn ℂ Phi0 N := by
  have heq : Set.EqOn Phi0 edgePhi0Blaschke N := by
    intro b hb
    unfold Phi0 edgePhi0Blaschke
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    rw [comb_phiY_eq_phiZeta (xiStar_pos.trans hy) hb]
  exact (edgePhi0Blaschke_differentiableOn.mono comb_band_sub_mid).congr heq

private lemma eventually_delta_pos_lt' (P : CutoffParams) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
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

/-- **The comb remainder `F = Φ̃` of the amplitude** (C11 (2), line 966; `E1`, `E2`).  Under the shell, for large `c'`:
`0 < c'`, `0 < δ < 1/10`, and there is `F`, holomorphic on `{|Im b - 1/2| < 1/8}`, with `F(i/2) = 0`,
`BD = -exp(c'Φ_0 + ΔΦ_δ - (3/2) φ_{ξ_*} + F)` on the band, `‖F‖, ‖F'‖, ‖F''‖ ≤ C λ` on `|Im b - 1/2| ≤ 1/16`,
`Re F(v + i/2) = 0` for real `v`, and `F(-b̄) = conj F(b)` on the band.  Class: proved from `E1`, `E2`
(`E1` is used only through the physical pair-width bound `ε'_k ≤ 1/8`). -/
theorem upperCfu_comb_data (h₁ : E1) (h₂ : E2) :
    UniformEst fun _ C P c d =>
      let δ := delta P.toCutoffParams c
      0 < c ∧ 0 < δ ∧ δ < 1 / 10 ∧ ∃ F : ℂ → ℂ,
        DifferentiableOn ℂ F N ∧ F (Complex.I / 2) = 0 ∧
        (∀ b ∈ N, BD P c d b = -Complex.exp
          ((c : ℂ) * Phi0 b + DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b + F b)) ∧
        (∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 →
          ‖F b‖ ≤ C * lam c ∧ ‖deriv F b‖ ≤ C * lam c ∧ ‖deriv (deriv F) b‖ ≤ C * lam c) ∧
        (∀ v : ℝ, (F ((v : ℂ) + Complex.I / 2)).re = 0) ∧
        (∀ b : ℂ, |b.im - 1 / 2| < 1 / 8 → F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) := by
  obtain ⟨r₁, hr₁, h₁⟩ := h₁
  obtain ⟨r₂, hr₂, h₂⟩ := h₂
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
  obtain ⟨c₃, hδ⟩ := eventually_atTop.mp (eventually_delta_pos_lt' P.toCutoffParams
    (show (0 : ℝ) < 1 / 10 by norm_num))
  refine ⟨max (max c₁ c₂) c₃, fun c hc d hd => ?_⟩
  have hc₁ : c₁ ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hc₂ : c₂ ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc₃ : c₃ ≤ c := (le_max_right _ _).trans hc
  obtain ⟨hcone, hδpos, hδlt⟩ := hδ c hc₃
  have hcpos : 0 < c := zero_lt_one.trans hcone
  obtain ⟨_, _, _, _, _, _, _, _, hw, _, _, _⟩ := h₁ c hc₁ d hd
  have hwidth (k : ℕ) (hk : 2 ≤ k) : |epsPrime P c k| ≤ 1 / 8 := by
    obtain ⟨_, _, hnn, hle, _⟩ := hw k hk
    rwa [abs_of_nonneg hnn]
  obtain ⟨L, hL, hexp, hL0, -, hbd, hz, hre⟩ := h₂ c hc₂ d hd
  refine ⟨hcpos, hδpos, hδlt, ?_⟩
  let δ := delta P.toCutoffParams c
  have hδ4 : δ < 1 / 4 := hδlt.trans (by norm_num)
  let F (b : ℂ) := L b - (c : ℂ) * Phi0 b - DeltaPhi δ b -
    ((π : ℂ) * Complex.I - (3 / 2 : ℂ) * phiY xiStar b)
  have hF : DifferentiableOn ℂ F N := by
    have hΔ := (differentiableOn_DeltaPhi_imStrip hδpos hδ4).mono comb_band_sub_strip
    have hφ : DifferentiableOn ℂ (phiY xiStar) N := fun _ hb =>
      (hasDerivAt_phiY (comb_band_sub_strip hb)).differentiableAt.differentiableWithinAt
    have hLN : DifferentiableOn ℂ L N := hL.mono fun b hb => by
      have := hb; change |b.im - 1 / 2| < 1 / 8 at this; exact this
    exact ((hLN.sub (differentiableOn_Phi0_band.const_mul (c : ℂ))).sub hΔ).sub
      ((differentiableOn_const (c := (π : ℂ) * Complex.I)).sub (hφ.const_mul (3 / 2)))
  refine ⟨F, hF, hz, ?_, fun b hb => (hbd b hb).2.2.2, hre, ?_⟩
  · intro b hb
    rw [← hexp b hb, ← Complex.exp_add_pi_mul_I]
    congr 1
    dsimp [F]
    ring
  · intro b hb
    exact Phit_neg_conj hcpos hwidth hL hexp hL0 δ hb

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.upperCfu_comb_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_comb_data

end FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
