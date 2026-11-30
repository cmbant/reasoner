module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuProduct
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuHermitian

/-!
# Reflection symmetry of the concrete comb and of its normalised logarithm

C11 (2), `cts:upper-design`, line 966 (`F(-b̄) = conj F(b)` for the comb remainder). For the concrete product
`BD` one has `BD(-b̄) = conj BD(b)` (`bd_neg_conj`). A holomorphic logarithm `L` of `BD` on the band
`|Im b - 1/2| < 1/8` with `L(i/2) = iπ` (the normalisation of `E2`) therefore satisfies
`L(-b̄) = conj L(b) + 2πi` (`log_neg_conj`), and the remainder `Φ̃ = L - c'Φ_0 - ΔΦ_δ - (iπ - (3/2) φ_{ξ_*})` of `E2`
is Hermitian, `Φ̃(-b̄) = conj Φ̃(b)` (`Phit_neg_conj`).
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real
open FormalResearch.ConjSymmetry

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip
open FormalResearch.ModularBootstrap.Upper.Design

/-- `Φ_0(-b̄) = conj Φ_0(b)`. -/
lemma Phi0_neg_conj (b : ℂ) : Phi0 (-starRingEnd ℂ b) = starRingEnd ℂ (Phi0 b) := by
  unfold Phi0
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [phiY_neg_conj, map_mul, Complex.conj_ofReal]

/-- `BD(-b̄) = conj BD(b)` on the strip `|Im b| < 7/8` under the physical-width bound. -/
theorem bd_neg_conj {P : UpperParams} {c d : ℝ} (hc : 0 < c)
    (hw : ∀ k : ℕ, 2 ≤ k → |epsPrime P c k| ≤ 1 / 8) {b : ℂ} (hb : |b.im| < 7 / 8) :
    BD P c d (-starRingEnd ℂ b) = starRingEnd ℂ (BD P c d b) := by
  have hP := (bd_pair_hasProdLocallyUniformlyOn (P := P) hc hw).hasProd (x := b) hb
  have h := hP.map (starRingEnd ℂ) Complex.continuous_conj
  have e : (starRingEnd ℂ ∘ fun j : ℕ => pairT (chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ))
      (epsPrime P c (j + 2)) b) =
      fun j : ℕ => pairT (chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) (epsPrime P c (j + 2))
        (-starRingEnd ℂ b) := by
    funext j
    simp [Function.comp, pairT_neg_conj]
  rw [e] at h
  unfold BD
  rw [map_mul, h.tprod_eq, hP.tprod_eq, blaschkeT_ofReal_neg_conj]

private lemma convex_band : Convex ℝ {b : ℂ | |b.im - 1 / 2| < 1 / 8} := by
  have : {b : ℂ | |b.im - 1 / 2| < 1 / 8} = Complex.imLm ⁻¹' (Ioo (3 / 8) (5 / 8)) := by
    ext b
    simp only [Set.mem_ofPred_eq, mem_preimage, Complex.imLm_coe, mem_Ioo, abs_lt]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [this]
  exact (convex_Ioo _ _).linear_preimage _

/-- Normalised logarithm of the comb: `L(-b̄) = conj L(b) + 2πi` on the band `|Im b - 1/2| < 1/8`
(the constant `2πi` comes from `L(i/2) = iπ`). A holomorphic logarithm of a function with `f(-b̄) = conj f(b)`,
which is zero-free on the band, is determined up to a constant, and the constant is fixed at `i/2`. -/
theorem log_neg_conj {f L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L {b : ℂ | |b.im - 1 / 2| < 1 / 8})
    (hexp : ∀ b : ℂ, |b.im - 1 / 2| < 1 / 8 → Complex.exp (L b) = f b)
    (hf : ∀ b : ℂ, |b.im - 1 / 2| < 1 / 8 → f (-starRingEnd ℂ b) = starRingEnd ℂ (f b))
    (hL0 : L (Complex.I / 2) = π * Complex.I) {b : ℂ} (hb : |b.im - 1 / 2| < 1 / 8) :
    L (-starRingEnd ℂ b) = starRingEnd ℂ (L b) + 2 * π * Complex.I := by
  set S : Set ℂ := {b : ℂ | |b.im - 1 / 2| < 1 / 8} with hS
  have hSo : IsOpen S :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
  have hsymm : ∀ b ∈ S, -starRingEnd ℂ b ∈ S := fun b hb => by simpa [hS] using hb
  set G : ℂ → ℂ := fun w => starRingEnd ℂ (L (-starRingEnd ℂ w)) with hG
  have hGd : DifferentiableOn ℂ G S := by
    intro u hu
    have hB : DifferentiableAt ℂ L (-starRingEnd ℂ u) := hL.differentiableAt (hSo.mem_nhds (hsymm u hu))
    have h1 : DifferentiableAt ℂ (fun w => L (-w)) (starRingEnd ℂ u) :=
      DifferentiableAt.comp (g := L) (f := fun w : ℂ => -w) (starRingEnd ℂ u) hB differentiableAt_id.neg
    exact (differentiableAt_conj_conj h1).differentiableWithinAt
  have hGexp : ∀ w ∈ S, Complex.exp (G w) = Complex.exp (L w) := by
    intro w hw
    simp only [hG]
    rw [Complex.exp_conj, hexp _ (hsymm w hw), hf w hw, Complex.conj_conj, hexp w hw]
  have hder : S.EqOn (deriv G) (deriv L) := by
    intro w hw
    have hGw : HasDerivAt G (deriv G w) w := (hGd.differentiableAt (hSo.mem_nhds hw)).hasDerivAt
    have hLw : HasDerivAt L (deriv L w) w := (hL.differentiableAt (hSo.mem_nhds hw)).hasDerivAt
    have h1 := hGw.cexp
    have h2 := hLw.cexp
    have hev : (fun z => Complex.exp (G z)) =ᶠ[𝓝 w] fun z => Complex.exp (L z) := by
      filter_upwards [hSo.mem_nhds hw] with z hz using hGexp z hz
    have h3 := h2.congr_of_eventuallyEq hev
    have h4 := h1.unique h3
    rw [hGexp w hw] at h4
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) h4
  obtain ⟨a, ha⟩ := hSo.exists_eq_add_of_deriv_eq (convex_band).isPreconnected hGd hL hder
  have h0 : (Complex.I / 2) ∈ S := by
    change |(Complex.I / 2 : ℂ).im - 1 / 2| < 1 / 8
    norm_num
  have hGi : G (Complex.I / 2) = -(π * Complex.I) := by
    simp only [hG]
    have : -starRingEnd ℂ (Complex.I / 2) = Complex.I / 2 := by
      simp only [map_div₀, Complex.conj_I, map_ofNat]; ring
    rw [this, hL0]
    simp [Complex.conj_ofReal]
  have ha0 := ha h0
  simp only [hGi, hL0] at ha0
  have hb' := ha hb
  simp only [hG] at hb'
  have : starRingEnd ℂ (L (-starRingEnd ℂ b)) = L b + a := hb'
  have h5 := congrArg (starRingEnd ℂ) this
  rw [Complex.conj_conj] at h5
  have ha' : a = -(2 * π * Complex.I) := by linear_combination -ha0
  rw [h5, ha']
  simp only [map_add, map_neg, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- `E2` / C11 (2), line 966: the comb remainder `Φ̃ = L - c'Φ_0 - ΔΦ_δ - (iπ - (3/2) φ_{ξ_*})` of the normalised
logarithm `L` of `BD` is Hermitian, `Φ̃(-b̄) = conj Φ̃(b)`, on the band `|Im b - 1/2| < 1/8`. Together with `Re Φ̃ = 0` this
is the oddness of `Im Φ̃` on `E_+`; it is the hypothesis `F(-b̄) = conj F(b)` of `upperCfu_amplitude_split` for `F = Φ̃`. -/
theorem Phit_neg_conj {P : UpperParams} {c d : ℝ} (hc : 0 < c)
    (hw : ∀ k : ℕ, 2 ≤ k → |epsPrime P c k| ≤ 1 / 8) {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L {b : ℂ | |b.im - 1 / 2| < 1 / 8})
    (hexp : ∀ b : ℂ, |b.im - 1 / 2| < 1 / 8 → Complex.exp (L b) = BD P c d b)
    (hL0 : L (Complex.I / 2) = π * Complex.I) (δ : ℝ) {b : ℂ} (hb : |b.im - 1 / 2| < 1 / 8) :
    (L (-starRingEnd ℂ b) - (c : ℂ) * Phi0 (-starRingEnd ℂ b) - DeltaPhi δ (-starRingEnd ℂ b) -
        (π * Complex.I - (3 / 2 : ℂ) * phiY xiStar (-starRingEnd ℂ b))) =
      starRingEnd ℂ (L b - (c : ℂ) * Phi0 b - DeltaPhi δ b - (π * Complex.I - (3 / 2 : ℂ) * phiY xiStar b)) := by
  have hbd : ∀ b : ℂ, |b.im - 1 / 2| < 1 / 8 → BD P c d (-starRingEnd ℂ b) = starRingEnd ℂ (BD P c d b) := by
    intro b hb
    refine bd_neg_conj hc hw ?_
    have := abs_lt.mp hb
    rw [abs_lt]; constructor <;> linarith [this.1, this.2]
  rw [log_neg_conj hL hexp hbd hL0 hb, Phi0_neg_conj, DeltaPhi_neg_conj, phiY_neg_conj]
  simp only [map_sub, map_mul, map_ofNat, map_div₀, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.log_neg_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_neg_conj

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.bd_neg_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bd_neg_conj

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.Phit_neg_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Phit_neg_conj

end FormalResearch.ModularBootstrap.FiveTerm
