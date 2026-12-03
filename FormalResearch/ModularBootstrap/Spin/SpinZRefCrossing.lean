module

public import FormalResearch.ModularBootstrap.Spin.SpinZH8Pairing
public import FormalResearch.ModularBootstrap.Spin.SpinZNarainCrossing

/-!
# SPIN-Z Part B (P6c, Milestones 1 & 1b): Signed Liouville Reference Crossing and Odd-Laguerre Pairing

Paper II, `spinning_integer_poincare.tex`, Section `isl:I2`(2) (`isl:eq-F1`, `isl:eq-F20`), and
Paper III, `spinning_integer_liouville.tex`, Lemma `spinnotes:L2`(1),(3) (`eq:L9`, `eq:L10`, `eq:L13`)
and Lemma `spinnotes:L0b`(3) (second bullet).
Design: `FormalResearch/ModularBootstrap/POINCARE_LAYER_DESIGN.md` (§1 table row "SPIN-Z `L.2`(3) & 2.1e",
§2 row P6c, §3a).

## Summary of results

1. **Milestone 1 — Vacuum-difference seed, spectral-density bridge, and thermal crossing:**
   * The vacuum-difference seed `psiVacDiff a τ` (`f_vac^{(a)} - f_vac^{(0)}`, `isl:eq-F1`, `eq:L9`)
     is built as the four-term signed sum of `Poincare.psiAB` at real parameters
     `A = -a/2 + e_L`, `B = -a/2 + e_R`, real common shift `s = a/2`, and integer spin
     `m = e_L - e_R` (`e_L, e_R ∈ {0, 1}`). We prove its chiral product form
     `√y · (e^{2π a y} - 1) · (1 - q)(1 - q̄)` (`psiVacDiff_eq_chiral_exp`), `SL(2, ℤ)`-invariance
     (`poincareSum_psiVacDiff_smul`), and Fourier–Laplace expansion (`poincareSum_psiVacDiff_expansion`).
   * **Spectral-density identification:** for every `c : ℕ+`, the four-term `rhoABTerm` combination
     equals `SpinZDensitySigma.rhoSig a 0 c` (`rhoSig_zero_eq_sum_rhoABTerm`); at `c = 1` and
     `a ≥ 2`, `rhoSig a 0 1 E J = (rhoV a E J : ℂ)` (`rhoSig_one_eq_rhoV`, `eq:L10`); summing over
     `c ≥ 1` gives `(rhoV a E J : ℂ) + rhoSigTail a 0 E J` (`rhoV_add_rhoSigTail_eq_sum_rhoAB`).
     Both `rhoV` and `rhoSigTail a 0` are real-valued (`rhoSigTail_im_eq_zero`), giving the real
     density `rhoSigTailReal a E J := (rhoSigTail a 0 E J).re`.
   * **Signed-reference measure decomposition (`spinnotes:L2`(1)):** because `ν_V`, `B_eff`, and
     `σ_{≥ 2}` have exponential growth (infinite total mass, so not Mathlib finite `SignedMeasure`s),
     we represent `σ_err = σ_{≥ 2} - δ_{(1, 1)}` and `μ_ref = ν_V + B_eff + σ_err = μ_+ + σ_err`
     as positive/negative measure pairs on `(ℝ × ℝ)`:
     - `sigmaGe2Pos a`, `sigmaGe2Neg a` (slice measures with positive/negative parts of `rhoSigTailReal`),
     - `sigmaErrPos a := sigmaGe2Pos a`, `sigmaErrNeg a := sigmaGe2Neg a + Measure.dirac (1, 1)`,
       `sigmaErrAbs a := sigmaErrPos a + sigmaErrNeg a` (total variation `|σ_err|`),
     - `muRefPos a := muPlus a + sigmaErrPos a`, `muRefNeg a := sigmaErrNeg a`,
       `muRefIntegral a f := ∫ p, f p ∂(muRefPos a) - ∫ p, f p ∂(muRefNeg a)`.
     Using `narainB_sub_dirac_add_dirac` (`(B - δ_{(0,0)}) + δ_{(0,0)} = B` for `a > 0`),
     the identity-seed contribution `-δ_{(0,0)} + δ_{(1,0)} + δ_{(0,1)} - δ_{(1,1)}` combines
     with `B` (`narainB a`) to form `narainBeff a` minus `δ_{(1,1)}`.
   * **Thermal crossing:** combining `Poincare.elementary_poincare_crossing_ofReal` for the four
     vacuum terms (`spinZ_vacPoincare_thermal_crossing`) with `SpinZNarainCrossing.narain_crossing`
     for `B` yields `spinZ_muRef_thermal_crossing`: for all `a ≥ 2` and real `β_L, β_R > 0`,
     `spinThermalX β_L β_R` is integrable against both `muRefPos a` and `muRefNeg a` and satisfies
     `muRefIntegral a (fun p => spinThermalX β_L β_R p.1 p.2) = -spinThermalXVac a β_L β_R`.

2. **Milestone 1b — Exact pairing `∫ Φ dμ_ref = -Φ_vac` and `eq:L13` on `\mathcal L_{\rm odd}`:**
   * Both `muRefPos a` and `muRefNeg a` are carried by `narOmega ⊆ spinConeB 0` and have finite
     diagonal Laplace transform `∫ exp(-2π β (t_L + t_R)) < ∞` for every `β > 0`.
   * Applying `SpinDTensorCayley.spin_tensor_cayley_integral` to `muRefPos a` and `muRefNeg a`
     separately, subtracting `spin_tensor_cayley_vac`, and invoking `spin_double_coeff_zero` proves
     `∫ ψ_m ⊗ ψ_n dμ_ref = -spinVacT a (ψ_m ⊗ ψ_n)` for all `Odd (m + n)` (`spinZ_muRef_pairing_lagPsi`).
   * Symmetrising and spanning gives **`spinZ_muRef_pairing_oddLagSpan`**: for all `a ≥ 2` and
     `Φ ∈ spinOddLagSpan`, `spinEvalT Φ` is integrable against `muRefPos a` and `muRefNeg a` and
     `muRefIntegral a (spinEvalT Φ) = -spinPhiVac a Φ` (`spinnotes:L2`(3)).
   * As an immediate corollary, we prove the signed half-mass inequality `eq:L13` both abstractly
     (`spinZ_eqL13_of_pairing`) and unconditionally on `spinOddLagSpan` (`spinZ_eqL13_oddLagSpan`),
     and record the conditional `M_2`-density extension to `SpinTestClass a`
     (`spinZ_muRef_pairing_of_sigmaErr_bound`) awaiting `eq:L17` (`spinnotes:L3`(1)–(2)).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology ModularGroup EisensteinSeries
open scoped Real BigOperators ENNReal MatrixGroups UpperHalfPlane

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.NumberTheory
open FormalResearch.ModularBootstrap.Poincare
open FormalResearch.ModularBootstrap.Spin
open FormalResearch.ModularBootstrap.LP

/-! ## Section 1: Vacuum-difference seed `psiVacDiff` (`f_vac^{(a)} - f_vac^{(0)}`) -/

/-- Real chiral parameter `A(e) = -a/2 + e` (`e ∈ {0, 1}`) of the vacuum-difference seed
`f_vac^{(a)} - f_vac^{(0)}` (`isl:I2`(2), `spinnotes:L2`). -/
noncomputable def vacParamR (a : ℝ) (e : ℕ) : ℝ :=
  -(a / 2) + (e : ℝ)

/-- Integer spin `m(e_L, e_R) = e_L - e_R` of the `(e_L, e_R)` vacuum-difference term. -/
def vacSpin (eL eR : ℕ) : ℤ :=
  (eL : ℤ) - (eR : ℤ)

/-- Integer-spin compatibility `A_L(e_L) - A_R(e_R) = m(e_L, e_R)` in `ℝ`. -/
lemma vacParamR_sub (a : ℝ) (eL eR : ℕ) :
    vacParamR a eL - vacParamR a eR = (vacSpin eL eR : ℝ) := by
  unfold vacParamR vacSpin
  push_cast
  ring

/-- Integer-spin compatibility in `ℂ`. -/
lemma vacParamC_sub (a : ℝ) (eL eR : ℕ) :
    ((vacParamR a eL : ℝ) : ℂ) - ((vacParamR a eR : ℝ) : ℂ) = (vacSpin eL eR : ℂ) := by
  exact_mod_cast vacParamR_sub a eL eR

/-- Adding the common shift `a / 2` to `vacParamR a e` recovers `(e : ℝ)`. -/
lemma vacParamR_add_half (a : ℝ) (e : ℕ) :
    vacParamR a e + a / 2 = (e : ℝ) := by
  unfold vacParamR
  ring

/-- Vacuum-difference seed `f_vac^{(a)} - f_vac^{(0)}` (`isl:eq-F1`, `eq:L9`) expressed as the
four-term signed sum of elementary common-shift seeds `Poincare.psiAB` with parameters
`(-a/2 + e_L, -a/2 + e_R)`, common shift `s = a/2`, and integer spin `e_L - e_R`. -/
noncomputable def psiVacDiff (a : ℝ) (τ : ℍ) : ℂ :=
  ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
    (-1 : ℂ) ^ (eL + eR) *
      psiAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ) (a / 2) (vacSpin eL eR) τ

/-- Chiral product form of the vacuum-difference seed (`isl:eq-F1`, `eq:L9`):
`psiVacDiff a τ = √y · (e^{2π a y} - 1) · (1 - q) · (1 - q̄)`
where `q = exp(2π i τ)` and `q̄ = exp(-2π i τ̄)`. -/
theorem psiVacDiff_eq_chiral_exp (a : ℝ) (τ : ℍ) :
    psiVacDiff a τ =
      ((Real.sqrt τ.im : ℝ) : ℂ) *
        (((Real.exp (2 * π * a * τ.im) - 1 : ℝ) : ℂ)) *
        (1 - cexp (2 * π * I * (τ : ℂ))) *
        (1 - cexp (-(2 * π * I * starRingEnd ℂ (τ : ℂ)))) := by
  unfold psiVacDiff
  simp_rw [psiAB_eq_chiral_exp (vacParamC_sub a _ _) (a / 2) τ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  unfold vacParamR
  have htau_sub : (τ : ℂ) - starRingEnd ℂ (τ : ℂ) = 2 * I * (τ.im : ℂ) := by
    apply Complex.ext <;> simp
    ring
  have hbase :
      2 * π * I * ((-(a / 2) : ℝ) : ℂ) * (τ : ℂ) -
        2 * π * I * ((-(a / 2) : ℝ) : ℂ) * starRingEnd ℂ (τ : ℂ) =
      ((2 * π * a * τ.im : ℝ) : ℂ) := by
    have h1 : 2 * π * I * ((-(a / 2) : ℝ) : ℂ) * (τ : ℂ) -
        2 * π * I * ((-(a / 2) : ℝ) : ℂ) * starRingEnd ℂ (τ : ℂ) =
        2 * π * I * ((-(a / 2) : ℝ) : ℂ) * ((τ : ℂ) - starRingEnd ℂ (τ : ℂ)) := by ring
    rw [h1, htau_sub]
    push_cast
    linear_combination (-2 * π * (a : ℂ) * (τ.im : ℂ)) * Complex.I_sq
  set E0 : ℂ := ((2 * π * a * τ.im : ℝ) : ℂ)
  set QL : ℂ := 2 * π * I * (τ : ℂ)
  set QR : ℂ := -(2 * π * I * starRingEnd ℂ (τ : ℂ))
  have h00 :
      2 * π * I * ((-(a / 2) + ((0 : ℕ) : ℝ) : ℝ) : ℂ) * (τ : ℂ) -
        2 * π * I * ((-(a / 2) + ((0 : ℕ) : ℝ) : ℝ) : ℂ) * starRingEnd ℂ (τ : ℂ) = E0 := by
    simpa [E0] using hbase
  have h01 :
      2 * π * I * ((-(a / 2) + ((0 : ℕ) : ℝ) : ℝ) : ℂ) * (τ : ℂ) -
        2 * π * I * ((-(a / 2) + ((1 : ℕ) : ℝ) : ℝ) : ℂ) * starRingEnd ℂ (τ : ℂ) = E0 + QR := by
    have hstep :
        2 * π * I * ((-(a / 2) + ((0 : ℕ) : ℝ) : ℝ) : ℂ) * (τ : ℂ) -
          2 * π * I * ((-(a / 2) + ((1 : ℕ) : ℝ) : ℝ) : ℂ) * starRingEnd ℂ (τ : ℂ) =
        (2 * π * I * ((-(a / 2) : ℝ) : ℂ) * (τ : ℂ) -
          2 * π * I * ((-(a / 2) : ℝ) : ℂ) * starRingEnd ℂ (τ : ℂ)) + QR := by
      simp only [Nat.cast_zero, Nat.cast_one, add_zero, QR]; push_cast; ring
    rw [hstep, hbase]
  have h10 :
      2 * π * I * ((-(a / 2) + ((1 : ℕ) : ℝ) : ℝ) : ℂ) * (τ : ℂ) -
        2 * π * I * ((-(a / 2) + ((0 : ℕ) : ℝ) : ℝ) : ℂ) * starRingEnd ℂ (τ : ℂ) = E0 + QL := by
    have hstep :
        2 * π * I * ((-(a / 2) + ((1 : ℕ) : ℝ) : ℝ) : ℂ) * (τ : ℂ) -
          2 * π * I * ((-(a / 2) + ((0 : ℕ) : ℝ) : ℝ) : ℂ) * starRingEnd ℂ (τ : ℂ) =
        (2 * π * I * ((-(a / 2) : ℝ) : ℂ) * (τ : ℂ) -
          2 * π * I * ((-(a / 2) : ℝ) : ℂ) * starRingEnd ℂ (τ : ℂ)) + QL := by
      simp only [Nat.cast_zero, Nat.cast_one, add_zero, QL]; push_cast; ring
    rw [hstep, hbase]
  have h11 :
      2 * π * I * ((-(a / 2) + ((1 : ℕ) : ℝ) : ℝ) : ℂ) * (τ : ℂ) -
        2 * π * I * ((-(a / 2) + ((1 : ℕ) : ℝ) : ℝ) : ℂ) * starRingEnd ℂ (τ : ℂ) = E0 + QL + QR := by
    have hstep :
        2 * π * I * ((-(a / 2) + ((1 : ℕ) : ℝ) : ℝ) : ℂ) * (τ : ℂ) -
          2 * π * I * ((-(a / 2) + ((1 : ℕ) : ℝ) : ℝ) : ℂ) * starRingEnd ℂ (τ : ℂ) =
        (2 * π * I * ((-(a / 2) : ℝ) : ℂ) * (τ : ℂ) -
          2 * π * I * ((-(a / 2) : ℝ) : ℂ) * starRingEnd ℂ (τ : ℂ)) + QL + QR := by
      simp only [Nat.cast_one, QL, QR]; push_cast; ring
    rw [hstep, hbase]
  have hshift :
      cexp E0 * (((1 - Real.exp (-(4 * π * (a / 2) * τ.im))) : ℝ) : ℂ) =
        (((Real.exp (2 * π * a * τ.im) - 1 : ℝ) : ℂ)) := by
    simp only [E0, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    congr 1
    have hmul : Real.exp (2 * π * a * τ.im) * Real.exp (-(4 * π * (a / 2) * τ.im)) = 1 := by
      rw [← Real.exp_add]
      have : 2 * π * a * τ.im + -(4 * π * (a / 2) * τ.im) = 0 := by ring
      rw [this, Real.exp_zero]
    linarith
  rw [h00, h01, h10, h11, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add]
  linear_combination
    ((Real.sqrt τ.im : ℝ) : ℂ) * (1 - cexp QL) * (1 - cexp QR) * hshift

/-- `T`-periodicity of the vacuum-difference seed `psiVacDiff`. -/
lemma psiVacDiff_T_smul (a : ℝ) (τ : ℍ) :
    psiVacDiff a (T • τ) = psiVacDiff a τ := by
  unfold psiVacDiff
  refine Finset.sum_congr rfl fun eL _ => Finset.sum_congr rfl fun eR _ => ?_
  rw [psiAB_T_smul]

/-- Absolute convergence of the Poincare sum of `psiVacDiff a` for `a ≥ 0` (`eq:L9`). -/
theorem summable_norm_liftSeed_psiVacDiff {a : ℝ} (ha : 0 ≤ a) (τ : ℍ) :
    Summable fun v : gammaSet 1 1 0 => ‖liftSeed (psiVacDiff a) v τ‖ := by
  have hs : 0 ≤ a / 2 := by linarith
  have hsum : Summable fun v : gammaSet 1 1 0 =>
      ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        ‖liftSeed (psiAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
          (a / 2) (vacSpin eL eR)) v τ‖ :=
    summable_sum fun eL _ => summable_sum fun eR _ =>
      summable_norm_liftSeed_psiAB _ _ hs _ τ
  refine hsum.of_nonneg_of_le (fun _ => norm_nonneg _) fun v => ?_
  unfold liftSeed psiVacDiff
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun eL _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun eR _ => ?_))
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- Linearity of `poincareSum` on the four-term decomposition of `psiVacDiff a` (`a ≥ 0`). -/
theorem poincareSum_psiVacDiff_eq_sum {a : ℝ} (ha : 0 ≤ a) (τ : ℍ) :
    poincareSum (psiVacDiff a) τ =
      ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        (-1 : ℂ) ^ (eL + eR) *
          poincareSum (psiAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
            (a / 2) (vacSpin eL eR)) τ := by
  have hs : 0 ≤ a / 2 := by linarith
  have hsum : ∀ eL eR : ℕ, Summable fun v : gammaSet 1 1 0 =>
      (-1 : ℂ) ^ (eL + eR) *
        liftSeed (psiAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
          (a / 2) (vacSpin eL eR)) v τ :=
    fun eL eR => ((summable_norm_liftSeed_psiAB _ _ hs _ τ).of_norm).mul_left _
  unfold poincareSum
  have hlhs : (fun v : gammaSet 1 1 0 => liftSeed (psiVacDiff a) v τ) =
      fun v => ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        (-1 : ℂ) ^ (eL + eR) *
          liftSeed (psiAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
            (a / 2) (vacSpin eL eR)) v τ := by
    ext v; rfl
  rw [hlhs, Summable.tsum_finsetSum (fun eL _ => summable_sum fun eR _ => hsum eL eR),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun eL _ => ?_
  rw [Summable.tsum_finsetSum (fun eR _ => hsum eL eR), Finset.mul_sum]
  refine Finset.sum_congr rfl fun eR _ => ?_
  rw [tsum_mul_left]
  ring

/-- **`SL(2, ℤ)`-invariance** of `poincareSum (psiVacDiff a)` (`spinnotes:L2`, `eq:L9`). -/
theorem poincareSum_psiVacDiff_smul (a : ℝ) (g : SL(2, ℤ)) (τ : ℍ) :
    poincareSum (psiVacDiff a) (g • τ) = poincareSum (psiVacDiff a) τ :=
  poincareSum_smul (psiVacDiff_T_smul a) g τ

/-! ## Section 2: Spectral-density identification (`c = 1` = `rhoV`, `c ≥ 2` = `rhoSigTail a 0`) and reality -/

/-- `ZMod.stdAddChar (-x)` is the complex conjugate of `ZMod.stdAddChar x`. -/
private lemma stdAddChar_neg_ref {c : ℕ} [NeZero c] (x : ZMod c) :
    (ZMod.stdAddChar (-x) : ℂ) = starRingEnd ℂ (ZMod.stdAddChar x : ℂ) := by
  have hmul : (ZMod.stdAddChar (-x) : ℂ) * (ZMod.stdAddChar x : ℂ) = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have hnorm : ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := by
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  have hconj : starRingEnd ℂ (ZMod.stdAddChar x : ℂ) * (ZMod.stdAddChar x : ℂ) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hne : (ZMod.stdAddChar x : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  exact mul_right_cancel₀ hne (hmul.trans hconj.symm)

/-- Reality of the Kloosterman sum `kloo c m J` via the involution `d ↦ -d` on `(ZMod c)ˣ`. -/
lemma kloo_im_eq_zero_spin (c : ℕ) [NeZero c] (m J : ℤ) : (kloo c m J).im = 0 := by
  have hconj : starRingEnd ℂ (kloo c m J) = kloo c m J := by
    unfold kloo
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.neg (ZMod c)ˣ) _ _ fun d => ?_
    rw [← stdAddChar_neg_ref]
    congr 1
    simp only [Equiv.neg_apply, Units.val_neg, inv_neg]
    ring
  have h := congrArg Complex.im hconj
  simp only [Complex.conj_im] at h
  linarith

/-- Reality of `chiC c A t` for real `c, A, t` with `0 ≤ t`. -/
lemma chiC_im_eq_zero_of_real (c A : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (chiC c (A : ℂ) (t : ℂ)).im = 0 := by
  rcases le_or_gt 0 A with hA | hA
  · have hsq : (((Real.sqrt (A * t) : ℝ) : ℂ)) ^ 2 = (A : ℂ) * (t : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (mul_nonneg hA ht), Complex.ofReal_mul]
    rw [chiC_eq_cos_of_sq hsq, ← Complex.ofReal_mul, ← Complex.ofReal_cos, Complex.ofReal_im]
  · have hsq : (((Real.sqrt ((-A) * t) : ℝ) : ℂ) * I) ^ 2 = (A : ℂ) * (t : ℂ) := by
      rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (mul_nonneg (by linarith) ht),
        Complex.I_sq]
      push_cast; ring
    rw [chiC_eq_cos_of_sq hsq, ← mul_assoc, ← Complex.ofReal_mul, Complex.cos_mul_I,
      ← Complex.ofReal_cosh, Complex.ofReal_im]

/-- Pointwise identification of `commonShiftDelta` at `vacParamR` with `deltaA` at `b = I / 2`. -/
lemma commonShiftDelta_vac_eq_deltaA (a s : ℝ) (c : ℕ+) (E : ℝ) (J : ℤ) (eL eR : ℕ) :
    commonShiftDelta (c : ℝ) ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ) s E (J : ℝ) =
      deltaA a (c : ℕ) (eL : ℝ) (eR : ℝ) s ((Complex.I : ℂ) / 2) (E + J) (E - J) := by
  unfold commonShiftDelta deltaA vacParamR
  have hI2 : 2 * (a : ℂ) * ((Complex.I : ℂ) / 2) ^ 2 = -((a : ℂ) / 2) := by
    have : ((Complex.I : ℂ) / 2) ^ 2 = -(1 / 4 : ℂ) := by
      rw [div_pow, Complex.I_sq]; norm_num
    rw [this]; ring
  have hL : ((-(a / 2) + (eL : ℝ) : ℝ) : ℂ) = 2 * (a : ℂ) * ((Complex.I : ℂ) / 2) ^ 2 + ((eL : ℝ) : ℂ) := by
    rw [hI2]; push_cast; ring
  have hR : ((-(a / 2) + (eR : ℝ) : ℝ) : ℂ) = 2 * (a : ℂ) * ((Complex.I : ℂ) / 2) ^ 2 + ((eR : ℝ) : ℂ) := by
    rw [hI2]; push_cast; ring
  have h1 : (((E + (J : ℝ)) / 2 : ℝ) : ℂ) = (((E + (J : ℝ)) : ℝ) : ℂ) / 2 := by push_cast; ring
  have h2 : (((E - (J : ℝ)) / 2 : ℝ) : ℂ) = (((E - (J : ℝ)) : ℝ) : ℂ) / 2 := by push_cast; ring
  rw [hL, hR, h1, h2]

/-- **Single-modulus density bridge (`isl:I2`(2), `spinnotes:L2`(1)):** for any real shift `s` and
every `c : ℕ+`, `rhoSigC a s c E J` equals the signed four-term sum of `Poincare.rhoABTerm`. -/
theorem rhoSigC_eq_sum_rhoABTerm (a s : ℝ) (c : ℕ+) (E : ℝ) (J : ℤ) :
    rhoSigC a s c E J =
      ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        (-1 : ℂ) ^ (eL + eR) *
          rhoABTerm c ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
            s (vacSpin eL eR) E J := by
  unfold rhoSigC rhoABTerm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun eL _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun eR _ => ?_
  rw [commonShiftDelta_vac_eq_deltaA]
  unfold vacSpin
  ring

/-- Specialisation of `rhoSigC_eq_sum_rhoABTerm` at `m = 0` (`s = a / 2`):
`rhoSig a 0 c E J` equals the four-term `rhoABTerm` sum for `P[f_vac^{(a)} - f_vac^{(0)}]`. -/
theorem rhoSig_zero_eq_sum_rhoABTerm (a : ℝ) (c : ℕ+) (E : ℝ) (J : ℤ) :
    rhoSig a 0 c E J =
      ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        (-1 : ℂ) ^ (eL + eR) *
          rhoABTerm c ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
            (a / 2) (vacSpin eL eR) E J := by
  unfold rhoSig
  rw [sub_zero]
  exact rhoSigC_eq_sum_rhoABTerm a (a / 2) c E J

/-- Exact evaluation `C_1(-b/2, u/2) = cosh(2π √(b u))` for `b ≥ 0`, `u ≥ 0`. -/
private lemma chiC_one_neg_half {b u : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u) :
    chiC 1 ((-(b / 2) : ℝ) : ℂ) ((u : ℂ) / 2) =
      ((Real.cosh (2 * π * Real.sqrt (b * u)) : ℝ) : ℂ) := by
  have hsq : (((Real.sqrt (b * u) / 2 : ℝ) : ℂ) * I) ^ 2 =
      ((-(b / 2) : ℝ) : ℂ) * ((u : ℂ) / 2) := by
    rw [mul_pow, ← Complex.ofReal_pow, div_pow, Real.sq_sqrt (mul_nonneg hb hu), Complex.I_sq]
    push_cast; ring
  rw [chiC_eq_cos_of_sq hsq]
  have harg : ((4 * π / 1 : ℝ) : ℂ) * (((Real.sqrt (b * u) / 2 : ℝ) : ℂ) * I) =
      ((2 * π * Real.sqrt (b * u) : ℝ) : ℂ) * I := by push_cast; ring
  rw [harg, Complex.cos_mul_I, Complex.ofReal_cosh]

/-- Exact chiral Virasoro difference at `c = 1`:
`C_1(-a/2, u/2) - C_1(-a/2 + 1, u/2) = D_a(u)` for `a ≥ 2`, `u ≥ 0`. -/
private lemma chiC_one_sub_eq_Da {a u : ℝ} (ha : 2 ≤ a) (hu : 0 ≤ u) :
    chiC 1 ((vacParamR a 0 : ℝ) : ℂ) ((u : ℂ) / 2) -
      chiC 1 ((vacParamR a 1 : ℝ) : ℂ) ((u : ℂ) / 2) =
      ((Da a u : ℝ) : ℂ) := by
  have h0 : vacParamR a 0 = -(a / 2) := by unfold vacParamR; simp
  have h1 : vacParamR a 1 = -((a - 2) / 2) := by unfold vacParamR; push_cast; ring
  rw [h0, h1, chiC_one_neg_half (by linarith) hu, chiC_one_neg_half (by linarith) hu]
  unfold Da
  push_cast
  ring

/-- Exact zero-level chiral difference at `c = 1`:
`C_1(0, u/2) - C_1(1, u/2) = D_0(u) = 2 sin²(π √(2 u))` for `u ≥ 0`. -/
private lemma chiC_one_zero_sub_one_eq_D0 {u : ℝ} (hu : 0 ≤ u) :
    chiC 1 (0 : ℂ) ((u : ℂ) / 2) - chiC 1 (1 : ℂ) ((u : ℂ) / 2) =
      ((D0 u : ℝ) : ℂ) := by
  have h0 : chiC 1 (0 : ℂ) ((u : ℂ) / 2) = 1 := by
    have hsq : (0 : ℂ) ^ 2 = (0 : ℂ) * ((u : ℂ) / 2) := by ring
    rw [chiC_eq_cos_of_sq hsq, mul_zero, Complex.cos_zero]
  have h1 : chiC 1 (1 : ℂ) ((u : ℂ) / 2) = ((Real.cos (2 * π * Real.sqrt (2 * u)) : ℝ) : ℂ) := by
    have hsq : (((Real.sqrt (2 * u) / 2 : ℝ) : ℂ)) ^ 2 = (1 : ℂ) * ((u : ℂ) / 2) := by
      rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by linarith)]
      push_cast; ring
    rw [chiC_eq_cos_of_sq hsq]
    have harg : ((4 * π / 1 : ℝ) : ℂ) * ((Real.sqrt (2 * u) / 2 : ℝ) : ℂ) =
        ((2 * π * Real.sqrt (2 * u) : ℝ) : ℂ) := by push_cast; ring
    rw [harg, Complex.ofReal_cos]
  rw [h0, h1]
  unfold D0
  have htrig : 1 - Real.cos (2 * π * Real.sqrt (2 * u)) =
      2 * Real.sin (π * Real.sqrt (2 * u)) ^ 2 := by
    have hc := Real.cos_two_mul (π * Real.sqrt (2 * u))
    have hsc := Real.sin_sq_add_cos_sq (π * Real.sqrt (2 * u))
    rw [show 2 * (π * Real.sqrt (2 * u)) = 2 * π * Real.sqrt (2 * u) by ring] at hc
    linarith
  rw [← htrig]
  push_cast
  ring

/-- **`c = 1` density bridge (`spinnotes:L2`(1), `eq:L10`):** for `a ≥ 2` and `|J| ≤ E`,
the `c = 1` term `rhoSig a 0 1 E J` of `P[f_vac^{(a)} - f_vac^{(0)}]` equals `(rhoV a E J : ℂ)`. -/
theorem rhoSig_one_eq_rhoV {a E : ℝ} (ha : 2 ≤ a) {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) :
    rhoSig a 0 1 E J = (rhoV a E J : ℂ) := by
  have h1 := abs_le.mp hEJ
  have huL : 0 ≤ E + (J : ℝ) := by linarith
  have huR : 0 ≤ E - (J : ℝ) := by linarith
  rw [rhoSig_zero_eq_sum_rhoABTerm]
  unfold rhoABTerm commonShiftDelta
  simp only [PNat.val_ofNat, Nat.cast_one, one_mul, kloo_one, mul_one,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hp : ∀ e : ℕ, ((vacParamR a e : ℝ) : ℂ) + ((a / 2 : ℝ) : ℂ) = (e : ℂ) := by
    intro e; rw [← Complex.ofReal_add, vacParamR_add_half, Complex.ofReal_natCast]
  have hhalfL : (((E + (J : ℝ)) / 2 : ℝ) : ℂ) = (((E + (J : ℝ)) : ℝ) : ℂ) / 2 := by push_cast; ring
  have hhalfR : (((E - (J : ℝ)) / 2 : ℝ) : ℂ) = (((E - (J : ℝ)) : ℝ) : ℂ) / 2 := by push_cast; ring
  simp_rw [hp, hhalfL, hhalfR]
  have hDaL := chiC_one_sub_eq_Da ha huL
  have hDaR := chiC_one_sub_eq_Da ha huR
  have hD0L := chiC_one_zero_sub_one_eq_D0 huL
  have hD0R := chiC_one_zero_sub_one_eq_D0 huR
  unfold rhoV
  rw [Complex.ofReal_mul]
  have hfactor :
      ((2 / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) : ℝ) : ℂ) *
        (chiC 1 ((vacParamR a 0 : ℝ) : ℂ) (((E + (J : ℝ)) : ℂ) / 2) *
          chiC 1 ((vacParamR a 0 : ℝ) : ℂ) (((E - (J : ℝ)) : ℂ) / 2) -
          chiC 1 (0 : ℂ) (((E + (J : ℝ)) : ℂ) / 2) *
            chiC 1 (0 : ℂ) (((E - (J : ℝ)) : ℂ) / 2) +
        -(chiC 1 ((vacParamR a 0 : ℝ) : ℂ) (((E + (J : ℝ)) : ℂ) / 2) *
          chiC 1 ((vacParamR a 1 : ℝ) : ℂ) (((E - (J : ℝ)) : ℂ) / 2) -
          chiC 1 (0 : ℂ) (((E + (J : ℝ)) : ℂ) / 2) *
            chiC 1 (1 : ℂ) (((E - (J : ℝ)) : ℂ) / 2)) +
        (-(chiC 1 ((vacParamR a 1 : ℝ) : ℂ) (((E + (J : ℝ)) : ℂ) / 2) *
          chiC 1 ((vacParamR a 0 : ℝ) : ℂ) (((E - (J : ℝ)) : ℂ) / 2) -
          chiC 1 (1 : ℂ) (((E + (J : ℝ)) : ℂ) / 2) *
            chiC 1 (0 : ℂ) (((E - (J : ℝ)) : ℂ) / 2)) +
        (chiC 1 ((vacParamR a 1 : ℝ) : ℂ) (((E + (J : ℝ)) : ℂ) / 2) *
          chiC 1 ((vacParamR a 1 : ℝ) : ℂ) (((E - (J : ℝ)) : ℂ) / 2) -
          chiC 1 (1 : ℂ) (((E + (J : ℝ)) : ℂ) / 2) *
            chiC 1 (1 : ℂ) (((E - (J : ℝ)) : ℂ) / 2)))) =
      ((2 / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) : ℝ) : ℂ) *
        ((Da a (E + (J : ℝ)) * Da a (E - (J : ℝ)) - D0 (E + (J : ℝ)) * D0 (E - (J : ℝ)) : ℝ) : ℂ) := by
    congr 1
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul,
      ← hDaL, ← hDaR, ← hD0L, ← hD0R]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_intCast]
    ring
  rw [← hfactor]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_intCast,
    Complex.ofReal_div, Complex.ofReal_ofNat, Nat.cast_zero, Nat.cast_one]
  ring

/-- Equivalence `ℕ ≃ ℕ+` aligning `n.succPNat` with `c : ℕ+`. -/
private def natEquivPNatRef : ℕ ≃ ℕ+ where
  toFun := Nat.succPNat
  invFun := fun c => (c : ℕ) - 1
  left_inv := fun n => by simp [Nat.succPNat]
  right_inv := fun c => PNat.eq (by have := c.pos; simp [Nat.succPNat]; omega)

/-- **Total spectral density bridge (`spinnotes:L2`(1), `isl:I2`(2)):** for `a ≥ 2` and `|J| < E`,
the signed four-term sum of `Poincare.rhoAB` for `P[f_vac^{(a)} - f_vac^{(0)}]` splits into
the `c = 1` Virasoro density `rhoV` plus the `c ≥ 2` tail `rhoSigTail a 0`. -/
theorem rhoV_add_rhoSigTail_eq_sum_rhoAB {a E : ℝ} (ha : 2 ≤ a) {J : ℤ} (hE : |(J : ℝ)| < E) :
    (rhoV a E J : ℂ) + rhoSigTail a 0 E J =
      ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        (-1 : ℂ) ^ (eL + eR) *
          rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
            (a / 2) (vacSpin eL eR) E J := by
  have hs : 0 ≤ a / 2 := by linarith
  have hsum : ∀ eL eR : ℕ, Summable fun c : ℕ+ =>
      (-1 : ℂ) ^ (eL + eR) *
        rhoABTerm c ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
          (a / 2) (vacSpin eL eR) E J :=
    fun eL eR => ((summable_norm_rhoABTerm _ _ hs _ J hE).of_norm).mul_left _
  have hsum_sig : Summable fun c : ℕ+ => rhoSig a 0 c E J := by
    simp_rw [rhoSig_zero_eq_sum_rhoABTerm]
    exact summable_sum fun eL _ => summable_sum fun eR _ => hsum eL eR
  have htsum_eq : ∑' c : ℕ+, rhoSig a 0 c E J =
      ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        (-1 : ℂ) ^ (eL + eR) *
          rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
            (a / 2) (vacSpin eL eR) E J := by
    simp_rw [rhoSig_zero_eq_sum_rhoABTerm]
    rw [Summable.tsum_finsetSum (fun eL _ => summable_sum fun eR _ => hsum eL eR)]
    refine Finset.sum_congr rfl fun eL _ => ?_
    rw [Summable.tsum_finsetSum (fun eR _ => hsum eL eR)]
    refine Finset.sum_congr rfl fun eR _ => ?_
    rw [tsum_mul_left]; rfl
  rw [← htsum_eq, ← natEquivPNatRef.tsum_eq (fun c : ℕ+ => rhoSig a 0 c E J)]
  have hsum_nat : Summable fun n : ℕ => rhoSig a 0 n.succPNat E J :=
    natEquivPNatRef.summable_iff.mpr hsum_sig
  change (rhoV a E J : ℂ) + rhoSigTail a 0 E J = ∑' n : ℕ, rhoSig a 0 n.succPNat E J
  rw [hsum_nat.tsum_eq_zero_add]
  have h0 : (0 : ℕ).succPNat = 1 := rfl
  rw [h0, rhoSig_one_eq_rhoV ha hE.le]
  rfl

/-- Reality of every single-modulus density `rhoSigC a s c E J` for `|J| ≤ E`. -/
lemma rhoSigC_im_eq_zero (a s : ℝ) (c : ℕ+) {E : ℝ} {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) :
    (rhoSigC a s c E J).im = 0 := by
  have h1 := abs_le.mp hEJ
  have htL : 0 ≤ (E + (J : ℝ)) / 2 := by linarith
  have htR : 0 ≤ (E - (J : ℝ)) / 2 := by linarith
  rw [rhoSigC_eq_sum_rhoABTerm]
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun eL _ => ?_
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun eR _ => ?_
  have hsign : ((-1 : ℂ) ^ (eL + eR)).im = 0 := by
    rw [show (-1 : ℂ) ^ (eL + eR) = (((-1 : ℝ) ^ (eL + eR) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_im]
  have hdelta : (commonShiftDelta (c : ℝ) ((vacParamR a eL : ℝ) : ℂ)
      ((vacParamR a eR : ℝ) : ℂ) s E (J : ℝ)).im = 0 := by
    unfold commonShiftDelta
    have hc1 := chiC_im_eq_zero_of_real (c : ℝ) (vacParamR a eL) htL
    have hc2 := chiC_im_eq_zero_of_real (c : ℝ) (vacParamR a eR) htR
    have hc3 : (chiC (c : ℝ) (((vacParamR a eL : ℝ) : ℂ) + (s : ℂ))
        (((E + (J : ℝ)) / 2 : ℝ) : ℂ)).im = 0 := by
      rw [← Complex.ofReal_add]
      exact chiC_im_eq_zero_of_real (c : ℝ) (vacParamR a eL + s) htL
    have hc4 : (chiC (c : ℝ) (((vacParamR a eR : ℝ) : ℂ) + (s : ℂ))
        (((E - (J : ℝ)) / 2 : ℝ) : ℂ)).im = 0 := by
      rw [← Complex.ofReal_add]
      exact chiC_im_eq_zero_of_real (c : ℝ) (vacParamR a eR + s) htR
    rw [Complex.sub_im, Complex.mul_im, Complex.mul_im, hc1, hc2, hc3, hc4]
    ring
  have hterm : (rhoABTerm c ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
      s (vacSpin eL eR) E J).im = 0 := by
    unfold rhoABTerm
    rw [Complex.mul_im, Complex.mul_im, Complex.ofReal_im, kloo_im_eq_zero_spin, hdelta]
    ring
  rw [Complex.mul_im, hsign, hterm]
  ring

/-- Reality of the `c ≥ 2` tail density `rhoSigTail a m E J` for `a > 0`, `0 ≤ m ≤ a/2`, `|J| ≤ E`. -/
theorem rhoSigTail_im_eq_zero {a m : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (hma : m ≤ a / 2)
    {E : ℝ} {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) :
    (rhoSigTail a m E J).im = 0 := by
  have hsum : Summable fun n : ℕ => rhoSig a m (n + 1).succPNat E J :=
    (rhoSigTail_le ha hm hma hEJ).1.of_norm
  unfold rhoSigTail
  have him : (∑' n : ℕ, rhoSig a m (n + 1).succPNat E J).im =
      ∑' n : ℕ, (rhoSig a m (n + 1).succPNat E J).im :=
    Complex.imCLM.map_tsum hsum
  rw [him]
  simp [rhoSig, rhoSigC_im_eq_zero _ _ _ hEJ]

/-- Real-valued `c ≥ 2` density `ρ_{σ, ≥ 2}(E, J) = Re(rhoSigTail a 0 E J)` (`spinnotes:L2`(1)). -/
noncomputable def rhoSigTailReal (a E : ℝ) (J : ℤ) : ℝ :=
  (rhoSigTail a 0 E J).re

/-- Coercing `rhoSigTailReal a E J` to `ℂ` recovers `rhoSigTail a 0 E J` for `a > 0`, `|J| ≤ E`. -/
lemma rhoSigTailReal_coe {a E : ℝ} (ha : 0 < a) {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) :
    (rhoSigTailReal a E J : ℂ) = rhoSigTail a 0 E J := by
  apply Complex.ext
  · simp [rhoSigTailReal]
  · simp [rhoSigTail_im_eq_zero ha le_rfl (by linarith) hEJ]

/-- Helper: finite sums of integrable functions on a set are integrable. -/
private lemma integrableOn_finset_sum_ref {ι E : Type*} [NormedAddCommGroup E] {s : Finset ι}
    {S : Set ℝ} {f : ι → ℝ → E} (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    IntegrableOn (fun x => ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have h1 := hf x (Finset.mem_insert_self x s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun y => ∑ i ∈ insert x s, f i y) = fun y => f x y + ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert hx
    rw [heq]
    exact h1.add h2

/-- Helper: Bochner integral on a set commutes with finite sums. -/
private lemma setIntegral_finset_sum_ref {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {S : Set ℝ} {f : ι → ℝ → E} (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    (∫ x in S, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in S, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have h1 := hf x (Finset.mem_insert_self x s)
    have h2 := integrableOn_finset_sum_ref fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun y => ∑ i ∈ insert x s, f i y) = fun y => f x y + ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert hx
    rw [heq, integral_add h1 h2, Finset.sum_insert hx,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- **Fourier–Laplace expansion of `P[f_vac^{(a)} - f_vac^{(0)}]` (`spinnotes:L2`(1), `eq:L9`):**
for `a ≥ 2` and `τ = x + i y ∈ ℍ`,
`P[psiVacDiff a](τ) = psiVacDiff a τ + √y ∑_{J ∈ ℤ} e^{2πi J x} ∫_{|J|}^∞ e^{-2π y E} (rhoV + rhoSigTail a 0)(E, J) dE`. -/
theorem poincareSum_psiVacDiff_expansion {a : ℝ} (ha : 2 ≤ a) (τ : ℍ) :
    poincareSum (psiVacDiff a) τ =
      psiVacDiff a τ +
        ((Real.sqrt τ.im : ℝ) : ℂ) *
          ∑' J : ℤ,
            cexp (2 * π * I * (J : ℂ) * (τ.re : ℂ)) *
              ∫ E in Ioi |(J : ℝ)|,
                cexp (-(2 * π * (τ.im : ℂ)) * (E : ℂ)) *
                  ((rhoV a E J : ℂ) + rhoSigTail a 0 E J) := by
  have ha0 : 0 ≤ a := by linarith
  have hs : 0 ≤ a / 2 := by linarith
  rw [poincareSum_psiVacDiff_eq_sum ha0 τ]
  simp_rw [elementary_poincare_expansion (vacParamC_sub a _ _) hs τ]
  have hsplit :
      (∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        (-1 : ℂ) ^ (eL + eR) *
          (psiAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ) (a / 2) (vacSpin eL eR) τ +
            ((Real.sqrt τ.im : ℝ) : ℂ) *
              ∑' J : ℤ, cexp (2 * π * I * (J : ℂ) * (τ.re : ℂ)) *
                ∫ E in Ioi |(J : ℝ)|, cexp (-(2 * π * (τ.im : ℂ)) * (E : ℂ)) *
                  rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
                    (a / 2) (vacSpin eL eR) E J)) =
      psiVacDiff a τ +
        ((Real.sqrt τ.im : ℝ) : ℂ) *
          ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
            ∑' J : ℤ, (-1 : ℂ) ^ (eL + eR) *
              (cexp (2 * π * I * (J : ℂ) * (τ.re : ℂ)) *
                ∫ E in Ioi |(J : ℝ)|, cexp (-(2 * π * (τ.im : ℂ)) * (E : ℂ)) *
                  rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
                    (a / 2) (vacSpin eL eR) E J) := by
    unfold psiVacDiff
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun eL _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun eR _ => ?_
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun J => by ring
  rw [hsplit]
  congr 2
  have hsumJ : ∀ eL eR : ℕ, Summable fun J : ℤ =>
      (-1 : ℂ) ^ (eL + eR) *
        (cexp (2 * π * I * (J : ℂ) * (τ.re : ℂ)) *
          ∫ E in Ioi |(J : ℝ)|, cexp (-(2 * π * (τ.im : ℂ)) * (E : ℂ)) *
            rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
              (a / 2) (vacSpin eL eR) E J) := by
    intro eL eR
    have hbase := summable_integral_exp_mul_norm_rhoAB
      ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ) hs
      (by have := τ.im_pos; positivity : 0 < 2 * π * τ.im) (vacSpin eL eR)
    refine Summable.of_norm (hbase.of_nonneg_of_le (fun _ => norm_nonneg _) fun J => ?_)
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul]
    have hphase : ‖cexp (2 * π * I * (J : ℂ) * (τ.re : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [hphase, one_mul]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(2 * (π : ℂ) * (τ.im : ℂ)) * (E : ℂ)).re = -(2 * π * τ.im) * E := by simp
    rw [hre]
  have htsum_swap :
      (∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        ∑' J : ℤ, (-1 : ℂ) ^ (eL + eR) *
          (cexp (2 * π * I * (J : ℂ) * (τ.re : ℂ)) *
            ∫ E in Ioi |(J : ℝ)|, cexp (-(2 * π * (τ.im : ℂ)) * (E : ℂ)) *
              rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
                (a / 2) (vacSpin eL eR) E J)) =
      ∑' J : ℤ, ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        (-1 : ℂ) ^ (eL + eR) *
          (cexp (2 * π * I * (J : ℂ) * (τ.re : ℂ)) *
            ∫ E in Ioi |(J : ℝ)|, cexp (-(2 * π * (τ.im : ℂ)) * (E : ℂ)) *
              rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
                (a / 2) (vacSpin eL eR) E J) := by
    rw [Summable.tsum_finsetSum (fun eL _ => summable_sum fun eR _ => hsumJ eL eR)]
    refine Finset.sum_congr rfl fun eL _ => ?_
    rw [Summable.tsum_finsetSum (fun eR _ => hsumJ eL eR)]
  rw [htsum_swap]
  refine tsum_congr fun J => ?_
  have hint : ∀ eL eR : ℕ, IntegrableOn
      (fun E : ℝ => (-1 : ℂ) ^ (eL + eR) *
        (cexp (-(2 * π * (τ.im : ℂ)) * (E : ℂ)) *
          rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
            (a / 2) (vacSpin eL eR) E J))
      (Ioi |(J : ℝ)|) :=
    fun eL eR => (integrableOn_laplace_rhoAB τ.im_pos _ _ hs _ J).const_mul _
  have hp :
      (∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        (-1 : ℂ) ^ (eL + eR) *
          (cexp (2 * π * I * (J : ℂ) * (τ.re : ℂ)) *
            ∫ E in Ioi |(J : ℝ)|, cexp (-(2 * π * (τ.im : ℂ)) * (E : ℂ)) *
              rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
                (a / 2) (vacSpin eL eR) E J)) =
      cexp (2 * π * I * (J : ℂ) * (τ.re : ℂ)) *
        ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
          ∫ E in Ioi |(J : ℝ)|, (-1 : ℂ) ^ (eL + eR) *
            (cexp (-(2 * π * (τ.im : ℂ)) * (E : ℂ)) *
              rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
                (a / 2) (vacSpin eL eR) E J) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun eL _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun eR _ => ?_
    rw [integral_const_mul]
    ring
  rw [hp]
  congr 1
  have hpull : ∀ eL ∈ Finset.range 2,
      (∑ eR ∈ Finset.range 2, ∫ E in Ioi |(J : ℝ)|, (-1 : ℂ) ^ (eL + eR) *
        (cexp (-(2 * π * (τ.im : ℂ)) * (E : ℂ)) *
          rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
            (a / 2) (vacSpin eL eR) E J)) =
      ∫ E in Ioi |(J : ℝ)|, ∑ eR ∈ Finset.range 2, (-1 : ℂ) ^ (eL + eR) *
        (cexp (-(2 * π * (τ.im : ℂ)) * (E : ℂ)) *
          rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
            (a / 2) (vacSpin eL eR) E J) :=
    fun eL _ => (setIntegral_finset_sum_ref fun eR _ => hint eL eR).symm
  rw [Finset.sum_congr rfl hpull,
    ← setIntegral_finset_sum_ref (fun eL _ => integrableOn_finset_sum_ref fun eR _ => hint eL eR)]
  refine setIntegral_congr_fun measurableSet_Ioi fun E hE => ?_
  rw [rhoV_add_rhoSigTail_eq_sum_rhoAB ha (mem_Ioi.mp hE), Finset.mul_sum]
  refine Finset.sum_congr rfl fun eL _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun eR _ => by ring

/-! ## Section 3: Signed reference measures `sigma_err` and `mu_ref = mu_+ + sigma_err` -/

/-- Generic integer-spin slice measure on `(ℝ × ℝ)` with nonnegative density `w J E` on `E > |J|`.
Note `nuV a = sliceMeasure (fun J E => rhoV a E J)` definitionally. -/
noncomputable def sliceMeasure (w : ℤ → ℝ → ℝ) : Measure (ℝ × ℝ) :=
  Measure.sum (fun J : ℤ =>
    ((volume.restrict (Ioi |(J : ℝ)|)).withDensity (fun E => ENNReal.ofReal (w J E))).map
      (sliceMap J))

/-- `lintegral` against `sliceMeasure w` unpacks to the `J`-sum of `E`-integrals. -/
theorem lintegral_sliceMeasure (w : ℤ → ℝ → ℝ) (hw : ∀ J : ℤ, Measurable (w J))
    {f : ℝ × ℝ → ENNReal} (hf : Measurable f) :
    ∫⁻ p, f p ∂(sliceMeasure w) =
      ∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (w J E) := by
  unfold sliceMeasure
  rw [lintegral_sum_measure]
  congr 1
  ext J
  rw [lintegral_map hf (measurable_sliceMap J),
    lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioi |(J : ℝ)|))
      (show Measurable (fun E => ENNReal.ofReal (w J E)) from ENNReal.measurable_ofReal.comp (hw J))
      (show Measurable (fun E => f (sliceMap J E)) from hf.comp (measurable_sliceMap J))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun E _ => mul_comm _ _

/-- Every `sliceMeasure w` is supported on the integer-spin cone `narOmega`. -/
lemma sliceMeasure_omega (w : ℤ → ℝ → ℝ) : sliceMeasure w narOmegaᶜ = 0 := by
  unfold sliceMeasure
  rw [Measure.sum_apply _ measurableSet_narOmega.compl]
  have hslice : ∀ J : ℤ,
      (((volume.restrict (Ioi |(J : ℝ)|)).withDensity
        (fun E => ENNReal.ofReal (w J E))).map (sliceMap J)) narOmegaᶜ = 0 := by
    intro J
    rw [Measure.map_apply (measurable_sliceMap J) measurableSet_narOmega.compl,
      withDensity_apply _ ((measurable_sliceMap J) measurableSet_narOmega.compl)]
    have hdisj : Disjoint (Ioi |(J : ℝ)|) (sliceMap J ⁻¹' narOmegaᶜ) := by
      rw [Set.disjoint_left]
      intro E hE hnot
      exact hnot (sliceMap_mem_narOmega hE)
    have hzero : (volume.restrict (Ioi |(J : ℝ)|)) (sliceMap J ⁻¹' narOmegaᶜ) = 0 := by
      rw [Measure.restrict_apply ((measurable_sliceMap J) measurableSet_narOmega.compl)]
      rw [hdisj.symm.inter_eq, measure_empty]
    exact setLIntegral_measure_zero _ _ hzero
  simp [hslice]

/-- Support on `narOmega` implies support on `spinConeB 0 = {p | 0 ≤ p.1 ∧ 0 ≤ p.2}`. -/
lemma measure_spinConeB_zero_compl_of_omega {μ : Measure (ℝ × ℝ)} (hμ : μ narOmegaᶜ = 0) :
    μ (spinConeB 0)ᶜ = 0 := by
  refine measure_mono_null ?_ hμ
  intro p hp hnar
  exact hp ⟨by linarith [hnar.1], by linarith [hnar.2.1]⟩

/-- Integrability and exact Bochner integral formula for a nonnegative measurable function against
`sliceMeasure w`. -/
lemma integrable_and_integral_sliceMeasure_of_nonneg {w : ℤ → ℝ → ℝ}
    (hw : ∀ J : ℤ, Measurable (w J)) (hwnn : ∀ (J : ℤ) {E : ℝ}, |(J : ℝ)| < E → 0 ≤ w J E)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) (hfnn : ∀ p : ℝ × ℝ, 0 ≤ f p)
    (hint : ∀ J : ℤ, IntegrableOn (fun E : ℝ => f (sliceMap J E) * w J E) (Ioi |(J : ℝ)|))
    (hsum : Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|, f (sliceMap J E) * w J E) :
    Integrable f (sliceMeasure w) ∧
      ∫ p : ℝ × ℝ, f p ∂(sliceMeasure w) =
        ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|, f (sliceMap J E) * w J E := by
  have hrow : ∀ J : ℤ,
      ∫⁻ E in Ioi |(J : ℝ)|, ENNReal.ofReal (f (sliceMap J E)) * ENNReal.ofReal (w J E) =
        ENNReal.ofReal (∫ E in Ioi |(J : ℝ)|, f (sliceMap J E) * w J E) := by
    intro J
    rw [ofReal_integral_eq_lintegral_ofReal (hint J)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE using
        mul_nonneg (hfnn _) (hwnn J (mem_Ioi.mp hE)))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
    rw [ENNReal.ofReal_mul (hfnn _)]
  have hlint : ∫⁻ p, ENNReal.ofReal (f p) ∂(sliceMeasure w) =
      ENNReal.ofReal (∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|, f (sliceMap J E) * w J E) := by
    rw [lintegral_sliceMeasure w hw
      (show Measurable (fun p => ENNReal.ofReal (f p)) from ENNReal.measurable_ofReal.comp hf)]
    simp_rw [hrow]
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun J => setIntegral_nonneg measurableSet_Ioi fun E hE =>
        mul_nonneg (hfnn _) (hwnn J (mem_Ioi.mp hE)))
      hsum]
  have hfin : ∫⁻ p, ‖f p‖ₑ ∂(sliceMeasure w) < ⊤ := by
    have heq : (fun p : ℝ × ℝ => ‖f p‖ₑ) = fun p => ENNReal.ofReal (f p) := by
      ext p; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hfnn p)]
    rw [heq, hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨⟨hf.aestronglyMeasurable, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hfnn) hf.aestronglyMeasurable,
    hlint, ENNReal.toReal_ofReal (tsum_nonneg fun J =>
      setIntegral_nonneg measurableSet_Ioi fun E hE =>
        mul_nonneg (hfnn _) (hwnn J (mem_Ioi.mp hE)))]

/-- Integrability and exact Bochner integral formula for a general real-valued measurable function
against `sliceMeasure w`, via `f = f⁺ - f⁻`. -/
theorem integrable_and_integral_sliceMeasure {w : ℤ → ℝ → ℝ}
    (hw : ∀ J : ℤ, Measurable (w J)) (hwnn : ∀ (J : ℤ) {E : ℝ}, |(J : ℝ)| < E → 0 ≤ w J E)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (hint : ∀ J : ℤ, IntegrableOn (fun E : ℝ => f (sliceMap J E) * w J E) (Ioi |(J : ℝ)|))
    (hsum : Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|, |f (sliceMap J E) * w J E|) :
    Integrable f (sliceMeasure w) ∧
      ∫ p : ℝ × ℝ, f p ∂(sliceMeasure w) =
        ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|, f (sliceMap J E) * w J E := by
  let fp : ℝ × ℝ → ℝ := fun p => max (f p) 0
  let fm : ℝ × ℝ → ℝ := fun p => max (-f p) 0
  have hfp_m : Measurable fp := hf.max measurable_const
  have hfm_m : Measurable fm := hf.neg.max measurable_const
  have hfp_int : ∀ J : ℤ, IntegrableOn (fun E : ℝ => fp (sliceMap J E) * w J E) (Ioi |(J : ℝ)|) := by
    intro J
    refine (hint J).norm.mono'
      ((hfp_m.comp (measurable_sliceMap J)).mul (hw J)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
    have hw0 := hwnn J (mem_Ioi.mp hE)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw0,
      abs_of_nonneg (le_max_right _ _)]
    exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) hw0
  have hfm_int : ∀ J : ℤ, IntegrableOn (fun E : ℝ => fm (sliceMap J E) * w J E) (Ioi |(J : ℝ)|) := by
    intro J
    refine (hint J).norm.mono'
      ((hfm_m.comp (measurable_sliceMap J)).mul (hw J)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
    have hw0 := hwnn J (mem_Ioi.mp hE)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw0,
      abs_of_nonneg (le_max_right _ _)]
    exact mul_le_mul_of_nonneg_right (max_le (neg_le_abs _) (abs_nonneg _)) hw0
  have hfp_sum : Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|, fp (sliceMap J E) * w J E := by
    refine hsum.of_nonneg_of_le
      (fun J => setIntegral_nonneg measurableSet_Ioi fun E hE =>
        mul_nonneg (le_max_right _ _) (hwnn J (mem_Ioi.mp hE))) fun J => ?_
    refine setIntegral_mono_on (hfp_int J) (hint J).abs measurableSet_Ioi fun E hE => ?_
    have hw0 := hwnn J (mem_Ioi.mp hE)
    rw [abs_mul, abs_of_nonneg hw0]
    exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) hw0
  have hfm_sum : Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|, fm (sliceMap J E) * w J E := by
    refine hsum.of_nonneg_of_le
      (fun J => setIntegral_nonneg measurableSet_Ioi fun E hE =>
        mul_nonneg (le_max_right _ _) (hwnn J (mem_Ioi.mp hE))) fun J => ?_
    refine setIntegral_mono_on (hfm_int J) (hint J).abs measurableSet_Ioi fun E hE => ?_
    have hw0 := hwnn J (mem_Ioi.mp hE)
    rw [abs_mul, abs_of_nonneg hw0]
    exact mul_le_mul_of_nonneg_right (max_le (neg_le_abs _) (abs_nonneg _)) hw0
  obtain ⟨hip, heqp⟩ := integrable_and_integral_sliceMeasure_of_nonneg hw hwnn hfp_m
    (fun _ => le_max_right _ _) hfp_int hfp_sum
  obtain ⟨him, heqm⟩ := integrable_and_integral_sliceMeasure_of_nonneg hw hwnn hfm_m
    (fun _ => le_max_right _ _) hfm_int hfm_sum
  have hsub : f = fun p => fp p - fm p := by
    ext p; dsimp only [fp, fm]
    rcases le_total 0 (f p) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  rw [hsub]
  refine ⟨hip.sub him, ?_⟩
  rw [integral_sub hip him, heqp, heqm, ← hfp_sum.tsum_sub hfm_sum]
  refine tsum_congr fun J => ?_
  rw [← integral_sub (hfp_int J) (hfm_int J)]
  refine setIntegral_congr_fun measurableSet_Ioi fun E _ => by ring

/-- Measurability of `E ↦ rhoSig a m c E J` on `ℝ`. -/
private lemma measurable_rhoSig (a m : ℝ) (c : ℕ+) (J : ℤ) :
    Measurable fun E : ℝ => rhoSig a m c E J := by
  have hc1 : ∀ (Z : ℂ), Measurable fun E : ℝ => chiC (c : ℝ) Z (((E + (J : ℝ)) : ℂ) / 2) := by
    intro Z
    have h1 : (fun E : ℝ => chiC (c : ℝ) Z (((E + (J : ℝ)) : ℂ) / 2)) =
        fun E : ℝ => chiC (c : ℝ) Z (((E + (J : ℝ)) / 2 : ℝ) : ℂ) := by
      ext E; congr 1; push_cast; ring
    rw [h1]
    exact (continuous_chiC_right (c : ℝ) Z).measurable.comp
      ((measurable_id.add measurable_const).div_const 2)
  have hc2 : ∀ (Z : ℂ), Measurable fun E : ℝ => chiC (c : ℝ) Z (((E - (J : ℝ)) : ℂ) / 2) := by
    intro Z
    have h1 : (fun E : ℝ => chiC (c : ℝ) Z (((E - (J : ℝ)) : ℂ) / 2)) =
        fun E : ℝ => chiC (c : ℝ) Z (((E - (J : ℝ)) / 2 : ℝ) : ℂ) := by
      ext E; congr 1; push_cast; ring
    rw [h1]
    exact (continuous_chiC_right (c : ℝ) Z).measurable.comp
      ((measurable_id.sub measurable_const).div_const 2)
  have hterm : ∀ eL eR : ℕ, Measurable fun E : ℝ =>
      (-1 : ℂ) ^ (eL + eR) * kloo (c : ℕ) ((eL : ℤ) - eR) J *
        deltaA a (c : ℕ) (eL : ℝ) (eR : ℝ) (a / 2 - m) ((Complex.I : ℂ) / 2) (E + J) (E - J) := by
    intro eL eR
    have hd : Measurable fun E : ℝ =>
        deltaA a (c : ℕ) (eL : ℝ) (eR : ℝ) (a / 2 - m) ((Complex.I : ℂ) / 2) (E + J) (E - J) := by
      have heq : (fun E : ℝ =>
          deltaA a (c : ℕ) (eL : ℝ) (eR : ℝ) (a / 2 - m) ((Complex.I : ℂ) / 2) (E + J) (E - J)) =
          fun E : ℝ =>
            chiC (c : ℝ) (2 * (a : ℂ) * ((Complex.I : ℂ) / 2) ^ 2 + (eL : ℝ)) (((E + (J : ℝ)) : ℂ) / 2) *
            chiC (c : ℝ) (2 * (a : ℂ) * ((Complex.I : ℂ) / 2) ^ 2 + (eR : ℝ)) (((E - (J : ℝ)) : ℂ) / 2) -
            chiC (c : ℝ) (2 * (a : ℂ) * ((Complex.I : ℂ) / 2) ^ 2 + (eL : ℝ) + ((a / 2 - m : ℝ) : ℂ)) (((E + (J : ℝ)) : ℂ) / 2) *
            chiC (c : ℝ) (2 * (a : ℂ) * ((Complex.I : ℂ) / 2) ^ 2 + (eR : ℝ) + ((a / 2 - m : ℝ) : ℂ)) (((E - (J : ℝ)) : ℂ) / 2) := by
        ext E; unfold deltaA; push_cast; rfl
      rw [heq]
      exact ((hc1 _).mul (hc2 _)).sub ((hc1 _).mul (hc2 _))
    exact measurable_const.mul hd
  have hpref : Measurable fun E : ℝ =>
      ((2 / (((c : ℕ+) : ℝ) * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_const.div (measurable_const.mul
        (Real.continuous_sqrt.measurable.comp ((measurable_id.pow_const 2).sub measurable_const))))
  have heq : (fun E : ℝ => rhoSig a m c E J) = fun E =>
      ((2 / (((c : ℕ+) : ℝ) * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) : ℝ) : ℂ) *
        (((((-1 : ℂ) ^ (0 + 0) * kloo (c : ℕ) (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) J *
            deltaA a (c : ℕ) ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) (a / 2 - m) ((Complex.I : ℂ) / 2) (E + J) (E - J)) +
          ((-1 : ℂ) ^ (0 + 1) * kloo (c : ℕ) (((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) J *
            deltaA a (c : ℕ) ((0 : ℕ) : ℝ) ((1 : ℕ) : ℝ) (a / 2 - m) ((Complex.I : ℂ) / 2) (E + J) (E - J))) +
         (((-1 : ℂ) ^ (1 + 0) * kloo (c : ℕ) (((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) J *
            deltaA a (c : ℕ) ((1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) (a / 2 - m) ((Complex.I : ℂ) / 2) (E + J) (E - J)) +
          ((-1 : ℂ) ^ (1 + 1) * kloo (c : ℕ) (((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) J *
            deltaA a (c : ℕ) ((1 : ℕ) : ℝ) ((1 : ℕ) : ℝ) (a / 2 - m) ((Complex.I : ℂ) / 2) (E + J) (E - J))))) := by
    ext E
    unfold rhoSig rhoSigC
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [heq]
  exact hpref.mul ((((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1))))

/-- Measurability of `E ↦ rhoSigTailReal a E J` on `ℝ`. -/
lemma measurable_rhoSigTailReal (a : ℝ) (J : ℤ) :
    Measurable fun E : ℝ => rhoSigTailReal a E J := by
  unfold rhoSigTailReal rhoSigTail
  exact Complex.continuous_re.measurable.comp
    (Measurable.tsum fun n => measurable_rhoSig a 0 (n + 1).succPNat J)

/-- Positive part `max (ρ_{σ, ≥ 2}) 0` of the real `c ≥ 2` density. -/
noncomputable def rhoSigTailPos (a E : ℝ) (J : ℤ) : ℝ :=
  max (rhoSigTailReal a E J) 0

/-- Negative part `max (-ρ_{σ, ≥ 2}) 0` of the real `c ≥ 2` density. -/
noncomputable def rhoSigTailNeg (a E : ℝ) (J : ℤ) : ℝ :=
  max (-rhoSigTailReal a E J) 0

/-- Positive part `σ_{≥ 2}^+` of the `c ≥ 2` density measure (`spinnotes:L2`(1)). -/
noncomputable def sigmaGe2Pos (a : ℝ) : Measure (ℝ × ℝ) :=
  sliceMeasure (fun J E => rhoSigTailPos a E J)

/-- Negative part `σ_{≥ 2}^-` of the `c ≥ 2` density measure (`spinnotes:L2`(1)). -/
noncomputable def sigmaGe2Neg (a : ℝ) : Measure (ℝ × ℝ) :=
  sliceMeasure (fun J E => rhoSigTailNeg a E J)

/-- Positive part of `σ_err = σ_{≥ 2} - δ_{(1, 1)}` (`spinnotes:L2`(1)). -/
noncomputable def sigmaErrPos (a : ℝ) : Measure (ℝ × ℝ) :=
  sigmaGe2Pos a

/-- Negative part of `σ_err = σ_{≥ 2} - δ_{(1, 1)}` (`spinnotes:L2`(1)). -/
noncomputable def sigmaErrNeg (a : ℝ) : Measure (ℝ × ℝ) :=
  sigmaGe2Neg a + Measure.dirac ((1 : ℝ), (1 : ℝ))

/-- Total variation measure `|σ_err| = |σ_{≥ 2}| + δ_{(1, 1)}` (`spinnotes:L2`(3), `eq:L13`, `eq:L17`). -/
noncomputable def sigmaErrAbs (a : ℝ) : Measure (ℝ × ℝ) :=
  sigmaErrPos a + sigmaErrNeg a

/-- Positive part `μ_ref^+ = μ_+ + σ_{≥ 2}^+ = ν_V + B_eff + σ_{≥ 2}^+` of the signed Liouville
reference measure `μ_ref` (`spinnotes:L2`(1)). -/
noncomputable def muRefPos (a : ℝ) : Measure (ℝ × ℝ) :=
  muPlus a + sigmaErrPos a

/-- Negative part `μ_ref^- = σ_{≥ 2}^- + δ_{(1, 1)}` of `μ_ref` (`spinnotes:L2`(1)). -/
noncomputable def muRefNeg (a : ℝ) : Measure (ℝ × ℝ) :=
  sigmaErrNeg a

/-- Signed pairing `∫ f dσ_err := ∫ f dσ_err^+ - ∫ f dσ_err^-`. -/
noncomputable def sigmaErrIntegral (a : ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, f p ∂(sigmaErrPos a) - ∫ p : ℝ × ℝ, f p ∂(sigmaErrNeg a)

/-- Signed pairing `∫ f dμ_ref := ∫ f dμ_ref^+ - ∫ f dμ_ref^-` (`spinnotes:L2`(3)). -/
noncomputable def muRefIntegral (a : ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, f p ∂(muRefPos a) - ∫ p : ℝ × ℝ, f p ∂(muRefNeg a)

lemma sigmaGe2Pos_omega (a : ℝ) : sigmaGe2Pos a narOmegaᶜ = 0 :=
  sliceMeasure_omega _

lemma sigmaGe2Neg_omega (a : ℝ) : sigmaGe2Neg a narOmegaᶜ = 0 :=
  sliceMeasure_omega _

lemma muRefPos_omega (a : ℝ) : muRefPos a narOmegaᶜ = 0 := by
  unfold muRefPos sigmaErrPos
  simp [muPlus_omega a, sigmaGe2Pos_omega a]

lemma muRefNeg_omega (a : ℝ) : muRefNeg a narOmegaᶜ = 0 := by
  unfold muRefNeg sigmaErrNeg
  have h11 : ((1 : ℝ), (1 : ℝ)) ∈ narOmega := ⟨by norm_num, by norm_num, 0, by norm_num⟩
  have hd : Measure.dirac ((1 : ℝ), (1 : ℝ)) narOmegaᶜ = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_narOmega.compl,
      Set.indicator_of_notMem (by simpa using h11)]
  simp [sigmaGe2Neg_omega a, hd]

lemma muRefPos_spinConeB_zero (a : ℝ) : muRefPos a (spinConeB 0)ᶜ = 0 :=
  measure_spinConeB_zero_compl_of_omega (muRefPos_omega a)

lemma muRefNeg_spinConeB_zero (a : ℝ) : muRefNeg a (spinConeB 0)ᶜ = 0 :=
  measure_spinConeB_zero_compl_of_omega (muRefNeg_omega a)

/-- Exact measure identity `(narainB a - δ_{(0,0)}) + δ_{(0,0)} = narainB a` for `a > 0`
(legitimate since `B{(0,0)} ≥ 2 Λ_a > 2 ≥ 1`, `dirac_le_B`). -/
lemma narainB_sub_dirac_add_dirac {a : ℝ} (ha : 0 < a) :
    (narainB a - Measure.dirac ((0 : ℝ), (0 : ℝ))) + Measure.dirac ((0 : ℝ), (0 : ℝ)) =
      narainB a := by
  ext s hs
  rw [FunLike.coe_add, Pi.add_apply, Measure.sub_apply hs (dirac_le_B ha)]
  exact tsub_add_cancel_of_le (dirac_le_B ha s)

/-- Exact relation between `narainBeff a` and `narainB a` integrals (`a > 0`):
for any continuous `narainB a`-integrable `f`, `f` is `narainBeff a`-integrable and
`∫ f dB_eff = ∫ f dB - f(0, 0) + f(1, 0) + f(0, 1)`. -/
theorem integrable_and_integral_narainBeff_of_narainB {a : ℝ} (ha : 0 < a)
    {f : ℝ × ℝ → ℝ} (hf_cont : Continuous f) (hfB : Integrable f (narainB a)) :
    Integrable f (narainBeff a) ∧
      ∫ p : ℝ × ℝ, f p ∂(narainBeff a) =
        (∫ p : ℝ × ℝ, f p ∂(narainB a)) - f (0, 0) + f (1, 0) + f (0, 1) := by
  have hf_sub : Integrable f (narainB a - Measure.dirac ((0 : ℝ), (0 : ℝ))) :=
    hfB.mono_measure Measure.sub_le
  have hf00 : Integrable f (Measure.dirac ((0 : ℝ), (0 : ℝ))) := integrable_dirac (by simp)
  have hf10 : Integrable f (Measure.dirac ((1 : ℝ), (0 : ℝ))) := integrable_dirac (by simp)
  have hf01 : Integrable f (Measure.dirac ((0 : ℝ), (1 : ℝ))) := integrable_dirac (by simp)
  have hadd0 : ∫ p : ℝ × ℝ, f p ∂(narainB a) =
      (∫ p : ℝ × ℝ, f p ∂(narainB a - Measure.dirac ((0 : ℝ), (0 : ℝ)))) + f (0, 0) := by
    conv_lhs => rw [← narainB_sub_dirac_add_dirac ha]
    rw [integral_add_measure hf_sub hf00, integral_dirac' f ((0 : ℝ), (0 : ℝ)) hf_cont.stronglyMeasurable]
  unfold narainBeff
  refine ⟨(hf_sub.add_measure hf10).add_measure hf01, ?_⟩
  rw [integral_add_measure (hf_sub.add_measure hf10) hf01,
    integral_add_measure hf_sub hf10,
    integral_dirac' f ((1 : ℝ), (0 : ℝ)) hf_cont.stronglyMeasurable,
    integral_dirac' f ((0 : ℝ), (1 : ℝ)) hf_cont.stronglyMeasurable]
  linarith

/-- Exponential integrability of `rhoV` and `‖rhoSigTail a 0‖` for any decay rate `α > 0`. -/
lemma integrableOn_and_summable_exp_rhoV_and_sigma {a α : ℝ} (ha : 2 ≤ a) (hα : 0 < α) :
    ((∀ J : ℤ, IntegrableOn (fun E : ℝ => Real.exp (-α * E) * rhoV a E J) (Ioi |(J : ℝ)|)) ∧
      Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|, Real.exp (-α * E) * rhoV a E J) ∧
    ((∀ J : ℤ, IntegrableOn (fun E : ℝ => Real.exp (-α * E) * |rhoSigTailReal a E J|) (Ioi |(J : ℝ)|)) ∧
      Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|, Real.exp (-α * E) * |rhoSigTailReal a E J|) := by
  have hs : 0 ≤ a / 2 := by linarith
  have hterm1 : ∀ (eL eR : ℕ) (J : ℤ),
      IntegrableOn (fun E : ℝ => Real.exp (-α * E) *
        ‖rhoABTerm 1 ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
          (a / 2) (vacSpin eL eR) E J‖) (Ioi |(J : ℝ)|) := by
    intro eL eR J
    obtain ⟨ρA, hρA⟩ : ∃ w : ℂ, w ^ 2 = ((vacParamR a eL : ℝ) : ℂ) :=
      ⟨((vacParamR a eL : ℝ) : ℂ) ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow _ 2⟩
    obtain ⟨ρB, hρB⟩ : ∃ w : ℂ, w ^ 2 = ((vacParamR a eR : ℝ) : ℂ) :=
      ⟨((vacParamR a eR : ℝ) : ℂ) ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow _ 2⟩
    exact (integrableOn_and_integral_exp_mul_norm_rhoABTerm_le 1 hρA hρB hs hα _ J).1
  have hsum1 : ∀ eL eR : ℕ, Summable fun J : ℤ =>
      ∫ E in Ioi |(J : ℝ)|, Real.exp (-α * E) *
        ‖rhoABTerm 1 ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
          (a / 2) (vacSpin eL eR) E J‖ := by
    intro eL eR
    obtain ⟨ρA, hρA⟩ : ∃ w : ℂ, w ^ 2 = ((vacParamR a eL : ℝ) : ℂ) :=
      ⟨((vacParamR a eL : ℝ) : ℂ) ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow _ 2⟩
    obtain ⟨ρB, hρB⟩ : ∃ w : ℂ, w ^ 2 = ((vacParamR a eR : ℝ) : ℂ) :=
      ⟨((vacParamR a eR : ℝ) : ℂ) ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow _ 2⟩
    set C : ℝ := ((((1 : ℕ+) : ℝ) ^ 2)⁻¹) *
      ((64 * π ^ 2 * (a / 2) / α) * Real.exp (8 * π ^ 2 * (|ρA.im| + |ρB.im|) ^ 2 / α))
    have hgeom : Summable fun J : ℤ => Real.exp (-(α * |(J : ℝ)| / 4)) := by
      have hr1 : Real.exp (-(α / 4)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hg : Summable fun n : ℕ => (Real.exp (-(α / 4))) ^ n :=
        summable_geometric_of_lt_one (Real.exp_pos _).le hr1
      have hcomp : (fun J : ℤ => Real.exp (-(α * |(J : ℝ)| / 4))) =
          fun J : ℤ => (Real.exp (-(α / 4))) ^ J.natAbs := by
        ext J
        rw [← Real.exp_nat_mul]
        congr 1
        have hna : (J.natAbs : ℝ) = |(J : ℝ)| := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
        rw [hna]; ring
      rw [hcomp, summable_int_iff_summable_nat_and_neg]
      exact ⟨by simpa using hg, by simpa using hg⟩
    exact (hgeom.mul_left C).of_nonneg_of_le
      (fun J => setIntegral_nonneg measurableSet_Ioi fun _ _ => by positivity)
      (fun J => (integrableOn_and_integral_exp_mul_norm_rhoABTerm_le 1 hρA hρB hs hα _ J).2)
  have htermAB : ∀ (eL eR : ℕ) (J : ℤ),
      IntegrableOn (fun E : ℝ => Real.exp (-α * E) *
        ‖rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
          (a / 2) (vacSpin eL eR) E J‖) (Ioi |(J : ℝ)|) := by
    intro eL eR J
    obtain ⟨ρA, hρA⟩ : ∃ w : ℂ, w ^ 2 = ((vacParamR a eL : ℝ) : ℂ) :=
      ⟨((vacParamR a eL : ℝ) : ℂ) ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow _ 2⟩
    obtain ⟨ρB, hρB⟩ : ∃ w : ℂ, w ^ 2 = ((vacParamR a eR : ℝ) : ℂ) :=
      ⟨((vacParamR a eR : ℝ) : ℂ) ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow _ 2⟩
    exact (integrableOn_and_integral_exp_mul_norm_rhoAB_le hρA hρB hs hα _ J).1
  have hsumAB : ∀ eL eR : ℕ, Summable fun J : ℤ =>
      ∫ E in Ioi |(J : ℝ)|, Real.exp (-α * E) *
        ‖rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
          (a / 2) (vacSpin eL eR) E J‖ :=
    fun eL eR => summable_integral_exp_mul_norm_rhoAB _ _ hs hα _
  have hrhoV_le : ∀ (J : ℤ) {E : ℝ}, |(J : ℝ)| < E →
      rhoV a E J ≤ ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        ‖rhoABTerm 1 ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
          (a / 2) (vacSpin eL eR) E J‖ := by
    intro J E hE
    have hpos := (rhoV_pos ha hE).le
    have heq : rhoV a E J = ‖rhoSig a 0 1 E J‖ := by
      rw [rhoSig_one_eq_rhoV ha hE.le, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
    rw [heq, rhoSig_zero_eq_sum_rhoABTerm]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun eL _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun eR _ => ?_))
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hrhoV_int : ∀ J : ℤ,
      IntegrableOn (fun E : ℝ => Real.exp (-α * E) * rhoV a E J) (Ioi |(J : ℝ)|) := by
    intro J
    have hdom : IntegrableOn (fun E : ℝ => ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        Real.exp (-α * E) *
          ‖rhoABTerm 1 ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
            (a / 2) (vacSpin eL eR) E J‖) (Ioi |(J : ℝ)|) :=
      integrableOn_finset_sum_ref fun eL _ => integrableOn_finset_sum_ref fun eR _ => hterm1 eL eR J
    refine hdom.mono' (((by fun_prop : Continuous fun E : ℝ => Real.exp (-α * E)).measurable.mul
      (measurable_rhoV a J)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
    have hEv := mem_Ioi.mp hE
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (rhoV_pos ha hEv).le)]
    calc Real.exp (-α * E) * rhoV a E J
        ≤ Real.exp (-α * E) * ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
            ‖rhoABTerm 1 ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
              (a / 2) (vacSpin eL eR) E J‖ :=
          mul_le_mul_of_nonneg_left (hrhoV_le J hEv) (Real.exp_pos _).le
      _ = _ := by simp_rw [Finset.mul_sum]
  have hrhoV_sum : Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|, Real.exp (-α * E) * rhoV a E J := by
    have hdom_sum : Summable fun J : ℤ => ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        ∫ E in Ioi |(J : ℝ)|, Real.exp (-α * E) *
          ‖rhoABTerm 1 ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
            (a / 2) (vacSpin eL eR) E J‖ :=
      summable_sum fun eL _ => summable_sum fun eR _ => hsum1 eL eR
    refine hdom_sum.of_nonneg_of_le
      (fun J => setIntegral_nonneg measurableSet_Ioi fun E hE =>
        mul_nonneg (Real.exp_pos _).le (rhoV_pos ha (mem_Ioi.mp hE)).le) fun J => ?_
    have hdom : IntegrableOn (fun E : ℝ => ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        Real.exp (-α * E) *
          ‖rhoABTerm 1 ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
            (a / 2) (vacSpin eL eR) E J‖) (Ioi |(J : ℝ)|) :=
      integrableOn_finset_sum_ref fun eL _ => integrableOn_finset_sum_ref fun eR _ => hterm1 eL eR J
    calc ∫ E in Ioi |(J : ℝ)|, Real.exp (-α * E) * rhoV a E J
        ≤ ∫ E in Ioi |(J : ℝ)|, ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
            Real.exp (-α * E) *
              ‖rhoABTerm 1 ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
                (a / 2) (vacSpin eL eR) E J‖ := by
          refine setIntegral_mono_on (hrhoV_int J) hdom measurableSet_Ioi fun E hE => ?_
          simp_rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hrhoV_le J (mem_Ioi.mp hE)) (Real.exp_pos _).le
      _ = ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
            ∫ E in Ioi |(J : ℝ)|, Real.exp (-α * E) *
              ‖rhoABTerm 1 ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
                (a / 2) (vacSpin eL eR) E J‖ := by
          rw [setIntegral_finset_sum_ref fun eL _ => integrableOn_finset_sum_ref fun eR _ => hterm1 eL eR J]
          refine Finset.sum_congr rfl fun eL _ => setIntegral_finset_sum_ref fun eR _ => hterm1 eL eR J
  -- Now bound `|rhoSigTailReal a E J| ≤ rhoV a E J + ∑_{eL, eR} ‖rhoAB ...‖`
  have hsig_le : ∀ (J : ℤ) {E : ℝ}, |(J : ℝ)| < E →
      |rhoSigTailReal a E J| ≤
        rhoV a E J + ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
          ‖rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
            (a / 2) (vacSpin eL eR) E J‖ := by
    intro J E hE
    have habs : |rhoSigTailReal a E J| = ‖rhoSigTail a 0 E J‖ := by
      rw [← rhoSigTailReal_coe (by linarith) hE.le, Complex.norm_real, Real.norm_eq_abs]
    rw [habs]
    have hsub : rhoSigTail a 0 E J =
        (∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
          (-1 : ℂ) ^ (eL + eR) *
            rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
              (a / 2) (vacSpin eL eR) E J) - (rhoV a E J : ℂ) := by
      rw [← rhoV_add_rhoSigTail_eq_sum_rhoAB ha hE]; ring
    rw [hsub]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rhoV_pos ha hE).le, add_comm]
    refine add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun eL _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun eR _ => ?_)))
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hsig_int : ∀ J : ℤ,
      IntegrableOn (fun E : ℝ => Real.exp (-α * E) * |rhoSigTailReal a E J|) (Ioi |(J : ℝ)|) := by
    intro J
    have hdom : IntegrableOn (fun E : ℝ => Real.exp (-α * E) * rhoV a E J +
        ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
          Real.exp (-α * E) *
            ‖rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
              (a / 2) (vacSpin eL eR) E J‖) (Ioi |(J : ℝ)|) :=
      (hrhoV_int J).add
        (integrableOn_finset_sum_ref fun eL _ => integrableOn_finset_sum_ref fun eR _ => htermAB eL eR J)
    refine hdom.mono' (((by fun_prop : Continuous fun E : ℝ => Real.exp (-α * E)).measurable.mul
      (measurable_abs.comp (measurable_rhoSigTailReal a J))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
    calc Real.exp (-α * E) * |rhoSigTailReal a E J|
        ≤ Real.exp (-α * E) * (rhoV a E J + ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
            ‖rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
              (a / 2) (vacSpin eL eR) E J‖) :=
          mul_le_mul_of_nonneg_left (hsig_le J (mem_Ioi.mp hE)) (Real.exp_pos _).le
      _ = _ := by rw [mul_add]; simp_rw [Finset.mul_sum]
  have hsig_sum : Summable fun J : ℤ =>
      ∫ E in Ioi |(J : ℝ)|, Real.exp (-α * E) * |rhoSigTailReal a E J| := by
    have hdom_sum : Summable fun J : ℤ =>
        (∫ E in Ioi |(J : ℝ)|, Real.exp (-α * E) * rhoV a E J) +
        ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
          ∫ E in Ioi |(J : ℝ)|, Real.exp (-α * E) *
            ‖rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
              (a / 2) (vacSpin eL eR) E J‖ :=
      hrhoV_sum.add (summable_sum fun eL _ => summable_sum fun eR _ => hsumAB eL eR)
    refine hdom_sum.of_nonneg_of_le
      (fun J => setIntegral_nonneg measurableSet_Ioi fun _ _ => by positivity) fun J => ?_
    have hdom : IntegrableOn (fun E : ℝ => Real.exp (-α * E) * rhoV a E J +
        ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
          Real.exp (-α * E) *
            ‖rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
              (a / 2) (vacSpin eL eR) E J‖) (Ioi |(J : ℝ)|) :=
      (hrhoV_int J).add
        (integrableOn_finset_sum_ref fun eL _ => integrableOn_finset_sum_ref fun eR _ => htermAB eL eR J)
    calc ∫ E in Ioi |(J : ℝ)|, Real.exp (-α * E) * |rhoSigTailReal a E J|
        ≤ ∫ E in Ioi |(J : ℝ)|, (Real.exp (-α * E) * rhoV a E J +
            ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
              Real.exp (-α * E) *
                ‖rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
                  (a / 2) (vacSpin eL eR) E J‖) := by
          refine setIntegral_mono_on (hsig_int J) hdom measurableSet_Ioi fun E hE => ?_
          simp_rw [← Finset.mul_sum, ← mul_add]
          exact mul_le_mul_of_nonneg_left (hsig_le J (mem_Ioi.mp hE)) (Real.exp_pos _).le
      _ = (∫ E in Ioi |(J : ℝ)|, Real.exp (-α * E) * rhoV a E J) +
            ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
              ∫ E in Ioi |(J : ℝ)|, Real.exp (-α * E) *
                ‖rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
                  (a / 2) (vacSpin eL eR) E J‖ := by
          rw [integral_add (hrhoV_int J)
              (integrableOn_finset_sum_ref fun eL _ => integrableOn_finset_sum_ref fun eR _ => htermAB eL eR J),
            setIntegral_finset_sum_ref fun eL _ => integrableOn_finset_sum_ref fun eR _ => htermAB eL eR J]
          congr 1
          refine Finset.sum_congr rfl fun eL _ => setIntegral_finset_sum_ref fun eR _ => htermAB eL eR J
  exact ⟨⟨hrhoV_int, hrhoV_sum⟩, ⟨hsig_int, hsig_sum⟩⟩

/-- Finite diagonal Laplace transform `∫ exp(-2π β (t_L + t_R)) dν < ∞` for all `β > 0`
on both `muRefPos a` and `muRefNeg a` (input to `spin_tensor_cayley_integral`). -/
theorem integrable_exp_muRef {a β : ℝ} (ha : 2 ≤ a) (hβ : 0 < β) :
    Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * β * (p.1 + p.2))) (muRefPos a) ∧
      Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * β * (p.1 + p.2))) (muRefNeg a) := by
  have hcont : Continuous fun p : ℝ × ℝ => Real.exp (-2 * π * β * (p.1 + p.2)) := by fun_prop
  obtain ⟨⟨hV_int, hV_sum⟩, ⟨hS_int, hS_sum⟩⟩ :=
    integrableOn_and_summable_exp_rhoV_and_sigma ha (by positivity : 0 < 2 * π * β)
  have heq_slice : ∀ (J : ℤ) (E : ℝ),
      Real.exp (-2 * π * β * ((sliceMap J E).1 + (sliceMap J E).2)) =
        Real.exp (-(2 * π * β) * E) := by
    intro J E; unfold sliceMap; congr 1; ring
  -- 1. `nuV a`
  have hnuV : Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * β * (p.1 + p.2))) (nuV a) := by
    have h := (integrable_and_integral_sliceMeasure_of_nonneg (w := fun J E => rhoV a E J)
      (fun J => measurable_rhoV a J) (fun J _ hE => (rhoV_pos ha hE).le)
      hcont.measurable (fun _ => (Real.exp_pos _).le)
      (fun J => by simpa only [heq_slice] using hV_int J)
      (by simpa only [heq_slice] using hV_sum)).1
    exact h
  -- 2. `narainBeff a` (from `lintegral_narainB_two_temp`)
  have hBeff : Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * β * (p.1 + p.2))) (narainBeff a) := by
    have hfin := (lintegral_narainB_two_temp a hβ hβ).1
    have hB : Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * β * (p.1 + p.2))) (narainB a) := by
      refine ⟨hcont.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
      refine hfin.trans_eq' ?_
      refine lintegral_congr fun p => ?_
      congr 2; ring
    exact (integrable_and_integral_narainBeff_of_narainB (by linarith) hcont hB).1
  -- 3. `sigmaGe2Pos a` and `sigmaGe2Neg a`
  have hpos_m : ∀ J : ℤ, Measurable fun E : ℝ => rhoSigTailPos a E J :=
    fun J => (measurable_rhoSigTailReal a J).max measurable_const
  have hneg_m : ∀ J : ℤ, Measurable fun E : ℝ => rhoSigTailNeg a E J :=
    fun J => (measurable_rhoSigTailReal a J).neg.max measurable_const
  have hSp_int : ∀ J : ℤ, IntegrableOn
      (fun E : ℝ => Real.exp (-(2 * π * β) * E) * rhoSigTailPos a E J) (Ioi |(J : ℝ)|) := by
    intro J
    refine (hS_int J).mono'
      (((by fun_prop : Continuous fun E : ℝ => Real.exp (-(2 * π * β) * E)).measurable.mul
        (hpos_m J)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with E _
    unfold rhoSigTailPos
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (le_max_right _ _))]
    exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (Real.exp_pos _).le
  have hSn_int : ∀ J : ℤ, IntegrableOn
      (fun E : ℝ => Real.exp (-(2 * π * β) * E) * rhoSigTailNeg a E J) (Ioi |(J : ℝ)|) := by
    intro J
    refine (hS_int J).mono'
      (((by fun_prop : Continuous fun E : ℝ => Real.exp (-(2 * π * β) * E)).measurable.mul
        (hneg_m J)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with E _
    unfold rhoSigTailNeg
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (le_max_right _ _))]
    exact mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _)) (Real.exp_pos _).le
  have hSp_sum : Summable fun J : ℤ =>
      ∫ E in Ioi |(J : ℝ)|, Real.exp (-(2 * π * β) * E) * rhoSigTailPos a E J :=
    hS_sum.of_nonneg_of_le
      (fun J => setIntegral_nonneg measurableSet_Ioi fun _ _ =>
        mul_nonneg (Real.exp_pos _).le (le_max_right _ _))
      (fun J => setIntegral_mono_on (hSp_int J) (hS_int J) measurableSet_Ioi fun E _ =>
        mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (Real.exp_pos _).le)
  have hSn_sum : Summable fun J : ℤ =>
      ∫ E in Ioi |(J : ℝ)|, Real.exp (-(2 * π * β) * E) * rhoSigTailNeg a E J :=
    hS_sum.of_nonneg_of_le
      (fun J => setIntegral_nonneg measurableSet_Ioi fun _ _ =>
        mul_nonneg (Real.exp_pos _).le (le_max_right _ _))
      (fun J => setIntegral_mono_on (hSn_int J) (hS_int J) measurableSet_Ioi fun E _ =>
        mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _)) (Real.exp_pos _).le)
  have hSp : Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * β * (p.1 + p.2))) (sigmaGe2Pos a) :=
    (integrable_and_integral_sliceMeasure_of_nonneg hpos_m (fun _ _ _ => le_max_right _ _)
      hcont.measurable (fun _ => (Real.exp_pos _).le)
      (fun J => by simpa only [heq_slice] using hSp_int J)
      (by simpa only [heq_slice] using hSp_sum)).1
  have hSn : Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * β * (p.1 + p.2))) (sigmaGe2Neg a) :=
    (integrable_and_integral_sliceMeasure_of_nonneg hneg_m (fun _ _ _ => le_max_right _ _)
      hcont.measurable (fun _ => (Real.exp_pos _).le)
      (fun J => by simpa only [heq_slice] using hSn_int J)
      (by simpa only [heq_slice] using hSn_sum)).1
  have h11 : Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * β * (p.1 + p.2)))
      (Measure.dirac ((1 : ℝ), (1 : ℝ))) := integrable_dirac (by simp)
  exact ⟨(hnuV.add_measure hBeff).add_measure hSp, hSn.add_measure h11⟩

/-! ## Section 4: Milestone 1 — Thermal crossing of the Poincare part and of `mu_ref` -/

/-- Exact identity-seed algebra for `f_vac^{(a)}`:
`∑_{e_L, e_R ∈ {0, 1}} (-1)^{e_L + e_R} X_{β_L, β_R}(-a/2 + e_L, -a/2 + e_R) = spinThermalXVac a β_L β_R`. -/
lemma sum_four_spinThermalX_vac (a βL βR : ℝ) :
    ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
      (-1 : ℝ) ^ (eL + eR) * spinThermalX βL βR (vacParamR a eL) (vacParamR a eR) =
      spinThermalXVac a βL βR := by
  have hexp_prod : ∀ gL gR : ℝ,
      ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        (-1 : ℝ) ^ (eL + eR) * Real.exp (-2 * π * (gL * vacParamR a eL + gR * vacParamR a eR)) =
        spinVacuumV a gL gR := by
    intro gL gR
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    unfold vacParamR spinVacuumV spinVacuumQ
    have hL0 : -2 * π * (gL * (-(a / 2) + (0 : ℕ))) = π * a * gL := by simp; ring
    have hL1 : -2 * π * (gL * (-(a / 2) + (1 : ℕ))) = π * a * gL + (-2 * π * gL) := by simp; ring
    have hR0 : -2 * π * (gR * (-(a / 2) + (0 : ℕ))) = π * a * gR := by simp; ring
    have hR1 : -2 * π * (gR * (-(a / 2) + (1 : ℕ))) = π * a * gR + (-2 * π * gR) := by simp; ring
    have hsplit : ∀ u v : ℝ, Real.exp (-2 * π * (u + v)) = Real.exp (-2 * π * u) * Real.exp (-2 * π * v) := by
      intro u v; rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, hsplit, hsplit, hsplit, hL0, hL1, hR0, hR1, Real.exp_add, Real.exp_add]
    ring
  unfold spinThermalX spinThermalXVac
  have h1 :
      (∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        (-1 : ℝ) ^ (eL + eR) *
          (Real.exp (-2 * π * (βL * vacParamR a eL + βR * vacParamR a eR)) -
            (βL * βR) ^ (-(1 / 2 : ℝ)) *
              Real.exp (-2 * π * (vacParamR a eL / βL + vacParamR a eR / βR)))) =
      (∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        (-1 : ℝ) ^ (eL + eR) * Real.exp (-2 * π * (βL * vacParamR a eL + βR * vacParamR a eR))) -
      (βL * βR) ^ (-(1 / 2 : ℝ)) *
        (∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
          (-1 : ℝ) ^ (eL + eR) *
            Real.exp (-2 * π * (βL⁻¹ * vacParamR a eL + βR⁻¹ * vacParamR a eR))) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun eL _ => Finset.sum_congr rfl fun eR _ => by ring
  rw [h1, hexp_prod βL βR, hexp_prod βL⁻¹ βR⁻¹]

/-- Exact identity-seed algebra for `f_vac^{(0)}`:
`∑_{e_L, e_R ∈ {0, 1}} (-1)^{e_L + e_R} X(e_L, e_R) = X(0,0) - X(1,0) - X(0,1) + X(1,1)`. -/
lemma sum_four_spinThermalX_atoms (βL βR : ℝ) :
    ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
      (-1 : ℝ) ^ (eL + eR) * spinThermalX βL βR (eL : ℝ) (eR : ℝ) =
      spinThermalX βL βR 0 0 - spinThermalX βL βR 1 0 -
        spinThermalX βL βR 0 1 + spinThermalX βL βR 1 1 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, zero_add]
  ring

/-- **Thermal crossing for the Poincare part `P[f_vac^{(a)} - f_vac^{(0)}]` (`spinnotes:L2`(3)):**
for `a ≥ 2` and real `β_L, β_R > 0`,
`∑_{J ∈ ℤ} ∫_{|J|}^∞ X_{β_L, β_R}(t_L, t_R) (ρ_V + ρ_{σ, ≥ 2})(E, J) dE`
`= -spinThermalXVac a β_L β_R + X(0,0) - X(1,0) - X(0,1) + X(1,1)`. -/
theorem spinZ_vacPoincare_thermal_crossing {a βL βR : ℝ} (ha : 2 ≤ a) (hL : 0 < βL) (hR : 0 < βR) :
    ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
        spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
          (rhoV a E J + rhoSigTailReal a E J) =
      -spinThermalXVac a βL βR +
        (spinThermalX βL βR 0 0 - spinThermalX βL βR 1 0 -
          spinThermalX βL βR 0 1 + spinThermalX βL βR 1 1) := by
  have hs : 0 ≤ a / 2 := by linarith
  have hint : ∀ eL eR : ℕ, ∀ J : ℤ, IntegrableOn
      (fun E : ℝ => (-1 : ℂ) ^ (eL + eR) *
        (((spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
            (a / 2) (vacSpin eL eR) E J))
      (Ioi |(J : ℝ)|) :=
    fun eL eR J => (integrableOn_spinThermalX_rhoAB _ _ hs _ J hL hR).const_mul _
  have hsumJ : ∀ eL eR : ℕ, Summable fun J : ℤ =>
      (-1 : ℂ) ^ (eL + eR) *
        ∫ E in Ioi |(J : ℝ)|,
          ((spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
            rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
              (a / 2) (vacSpin eL eR) E J := by
    intro eL eR
    have hnorm := summable_integral_norm_spinThermalX_rhoAB
      ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ) hs (vacSpin eL eR) hL hR
    have hns : Summable fun J : ℤ =>
        ‖∫ E in Ioi |(J : ℝ)|,
          ((spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
            rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
              (a / 2) (vacSpin eL eR) E J‖ :=
      hnorm.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun J => norm_integral_le_integral_norm (fun E =>
          ((spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
            rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
              (a / 2) (vacSpin eL eR) E J))
    exact hns.of_norm.mul_left _
  -- Prove the identity in `ℂ` and project to `ℝ` via `Complex.ofReal_injective`
  apply Complex.ofReal_injective
  have hlhs :
      (((∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
          spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
            (rhoV a E J + rhoSigTailReal a E J)) : ℝ) : ℂ) =
      ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
        ((spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          ((rhoV a E J : ℂ) + rhoSigTail a 0 E J) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun J => ?_
    have hcoe :
        (((∫ E in Ioi |(J : ℝ)|,
          spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
            (rhoV a E J + rhoSigTailReal a E J)) : ℝ) : ℂ) =
        ∫ E in Ioi |(J : ℝ)|,
          (((spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
            (rhoV a E J + rhoSigTailReal a E J) : ℝ) : ℂ)) :=
      (integral_ofReal (f := fun E : ℝ =>
        spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
          (rhoV a E J + rhoSigTailReal a E J))).symm
    rw [hcoe]
    refine setIntegral_congr_fun measurableSet_Ioi fun E hE => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_add, rhoSigTailReal_coe (by linarith) (mem_Ioi.mp hE).le]
  rw [hlhs]
  have hrow : ∀ J : ℤ,
      (∫ E in Ioi |(J : ℝ)|,
        ((spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          ((rhoV a E J : ℂ) + rhoSigTail a 0 E J)) =
      ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        (-1 : ℂ) ^ (eL + eR) *
          ∫ E in Ioi |(J : ℝ)|,
            ((spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
              rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
                (a / 2) (vacSpin eL eR) E J := by
    intro J
    have h1 :
        (∫ E in Ioi |(J : ℝ)|,
          ((spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
            ((rhoV a E J : ℂ) + rhoSigTail a 0 E J)) =
        ∫ E in Ioi |(J : ℝ)|, ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
          (-1 : ℂ) ^ (eL + eR) *
            (((spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
              rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
                (a / 2) (vacSpin eL eR) E J) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun E hE => ?_
      rw [rhoV_add_rhoSigTail_eq_sum_rhoAB ha (mem_Ioi.mp hE), Finset.mul_sum]
      refine Finset.sum_congr rfl fun eL _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun eR _ => by ring
    rw [h1, setIntegral_finset_sum_ref (fun eL _ => integrableOn_finset_sum_ref fun eR _ => hint eL eR J)]
    refine Finset.sum_congr rfl fun eL _ => ?_
    rw [setIntegral_finset_sum_ref (fun eR _ => hint eL eR J)]
    refine Finset.sum_congr rfl fun eR _ => integral_const_mul _ _
  simp_rw [hrow]
  rw [Summable.tsum_finsetSum (fun eL _ => summable_sum fun eR _ => hsumJ eL eR)]
  have hsum2 :
      (∑ eL ∈ Finset.range 2, ∑' J : ℤ, ∑ eR ∈ Finset.range 2,
        (-1 : ℂ) ^ (eL + eR) *
          ∫ E in Ioi |(J : ℝ)|,
            ((spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
              rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
                (a / 2) (vacSpin eL eR) E J) =
      ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        (-1 : ℂ) ^ (eL + eR) *
          (∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
            ((spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
              rhoAB ((vacParamR a eL : ℝ) : ℂ) ((vacParamR a eR : ℝ) : ℂ)
                (a / 2) (vacSpin eL eR) E J) := by
    refine Finset.sum_congr rfl fun eL _ => ?_
    rw [Summable.tsum_finsetSum (fun eR _ => hsumJ eL eR)]
    refine Finset.sum_congr rfl fun eR _ => tsum_mul_left
  rw [hsum2]
  simp_rw [elementary_poincare_crossing_ofReal (vacParamR_sub a _ _) hs hL hR,
    vacParamR_add_half]
  rw [← sum_four_spinThermalX_vac a βL βR, ← sum_four_spinThermalX_atoms βL βR]
  push_cast
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun eL _ => ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun eR _ => by ring

/-- **Headline (Milestone 1, `spinnotes:L2`(3)): Real-temperature joint crossing of `μ_ref`.**
For all `a ≥ 2` and real `β_L, β_R > 0`, `spinThermalX β_L β_R` is integrable against both
`muRefPos a` and `muRefNeg a` and satisfies
`∫ X_{β_L, β_R} dμ_ref^+ - ∫ X_{β_L, β_R} dμ_ref^- = -spinThermalXVac a β_L β_R`. -/
theorem spinZ_muRef_thermal_crossing {a βL βR : ℝ} (ha : 2 ≤ a) (hL : 0 < βL) (hR : 0 < βR) :
    Integrable (fun p : ℝ × ℝ => spinThermalX βL βR p.1 p.2) (muRefPos a) ∧
    Integrable (fun p : ℝ × ℝ => spinThermalX βL βR p.1 p.2) (muRefNeg a) ∧
    muRefIntegral a (fun p : ℝ × ℝ => spinThermalX βL βR p.1 p.2) = -spinThermalXVac a βL βR := by
  let X : ℝ × ℝ → ℝ := fun p => spinThermalX βL βR p.1 p.2
  have hX_cont : Continuous X := by unfold X spinThermalX; fun_prop
  set δ : ℝ := min (min βL βR) (min βL⁻¹ βR⁻¹)
  have hδ : 0 < δ := lt_min (lt_min hL hR) (lt_min (inv_pos.mpr hL) (inv_pos.mpr hR))
  set C_X : ℝ := 1 + (βL * βR) ^ (-(1 / 2 : ℝ))
  have hX_dom : ∀ p : ℝ × ℝ, 0 ≤ p.1 → 0 ≤ p.2 →
      |X p| ≤ C_X * Real.exp (-(2 * π * δ) * (p.1 + p.2)) := by
    intro p hp1 hp2
    have h1 : Real.exp (-2 * π * (βL * p.1 + βR * p.2)) ≤ Real.exp (-(2 * π * δ) * (p.1 + p.2)) := by
      refine Real.exp_le_exp.mpr ?_
      have hL' : δ ≤ βL := (min_le_left _ _).trans (min_le_left _ _)
      have hR' : δ ≤ βR := (min_le_left _ _).trans (min_le_right _ _)
      have hpi : 0 < 2 * π := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hL' hp1, mul_le_mul_of_nonneg_right hR' hp2]
    have h2 : Real.exp (-2 * π * (p.1 / βL + p.2 / βR)) ≤ Real.exp (-(2 * π * δ) * (p.1 + p.2)) := by
      refine Real.exp_le_exp.mpr ?_
      have hL' : δ ≤ βL⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
      have hR' : δ ≤ βR⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
      have hpi : 0 < 2 * π := by positivity
      rw [div_eq_inv_mul, div_eq_inv_mul]
      nlinarith [mul_le_mul_of_nonneg_right hL' hp1, mul_le_mul_of_nonneg_right hR' hp2]
    unfold X spinThermalX
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.rpow_pos_of_pos (mul_pos hL hR) _),
      abs_of_pos (Real.exp_pos _)]
    have hc : 0 ≤ (βL * βR) ^ (-(1 / 2 : ℝ)) := by positivity
    calc Real.exp (-2 * π * (βL * p.1 + βR * p.2)) +
          (βL * βR) ^ (-(1 / 2 : ℝ)) * Real.exp (-2 * π * (p.1 / βL + p.2 / βR))
        ≤ Real.exp (-(2 * π * δ) * (p.1 + p.2)) +
          (βL * βR) ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 * π * δ) * (p.1 + p.2)) := by gcongr
      _ = C_X * Real.exp (-(2 * π * δ) * (p.1 + p.2)) := by dsimp only [C_X]; ring
  obtain ⟨⟨hV_int, hV_sum⟩, ⟨hS_int, hS_sum⟩⟩ :=
    integrableOn_and_summable_exp_rhoV_and_sigma ha (by positivity : 0 < 2 * π * δ)
  -- Helper: slice integrability & summability for `X * w` bounded by `C_X * exp(-2πδ E) * w`
  have hslice_dom : ∀ {w : ℤ → ℝ → ℝ},
      (∀ J : ℤ, Measurable (w J)) →
      (∀ (J : ℤ) {E : ℝ}, |(J : ℝ)| < E → 0 ≤ w J E) →
      (∀ J : ℤ, IntegrableOn (fun E : ℝ => Real.exp (-(2 * π * δ) * E) * w J E) (Ioi |(J : ℝ)|)) →
      (Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|, Real.exp (-(2 * π * δ) * E) * w J E) →
      (∀ J : ℤ, IntegrableOn (fun E : ℝ => X (sliceMap J E) * w J E) (Ioi |(J : ℝ)|)) ∧
      (Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|, |X (sliceMap J E) * w J E|) := by
    intro w hw hwnn hintw hsumw
    have hpt : ∀ (J : ℤ) {E : ℝ}, |(J : ℝ)| < E →
        |X (sliceMap J E) * w J E| ≤ C_X * (Real.exp (-(2 * π * δ) * E) * w J E) := by
      intro J E hE
      have h1 := abs_lt.mp hE
      have htL : 0 ≤ (sliceMap J E).1 := by unfold sliceMap; linarith
      have htR : 0 ≤ (sliceMap J E).2 := by unfold sliceMap; linarith
      have hsumE : (sliceMap J E).1 + (sliceMap J E).2 = E := by unfold sliceMap; ring
      rw [abs_mul, abs_of_nonneg (hwnn J hE)]
      have hXle := hX_dom (sliceMap J E) htL htR
      rw [hsumE] at hXle
      calc |X (sliceMap J E)| * w J E
          ≤ (C_X * Real.exp (-(2 * π * δ) * E)) * w J E :=
            mul_le_mul_of_nonneg_right hXle (hwnn J hE)
        _ = C_X * (Real.exp (-(2 * π * δ) * E) * w J E) := by ring
    have hi : ∀ J : ℤ, IntegrableOn (fun E : ℝ => X (sliceMap J E) * w J E) (Ioi |(J : ℝ)|) := by
      intro J
      refine ((hintw J).const_mul C_X).mono'
        (((hX_cont.measurable.comp (measurable_sliceMap J)).mul (hw J)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
      rw [Real.norm_eq_abs]; exact hpt J (mem_Ioi.mp hE)
    refine ⟨hi, (hsumw.mul_left C_X).of_nonneg_of_le
      (fun J => setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _) fun J => ?_⟩
    calc ∫ E in Ioi |(J : ℝ)|, |X (sliceMap J E) * w J E|
        ≤ ∫ E in Ioi |(J : ℝ)|, C_X * (Real.exp (-(2 * π * δ) * E) * w J E) :=
          setIntegral_mono_on (hi J).abs ((hintw J).const_mul C_X) measurableSet_Ioi
            fun E hE => hpt J (mem_Ioi.mp hE)
      _ = C_X * ∫ E in Ioi |(J : ℝ)|, Real.exp (-(2 * π * δ) * E) * w J E :=
          integral_const_mul _ _
  -- 1. `nuV a`
  obtain ⟨hXV_int, hXV_sum⟩ := hslice_dom (fun J => measurable_rhoV a J)
    (fun J _ hE => (rhoV_pos ha hE).le) hV_int hV_sum
  obtain ⟨hi_nuV, heq_nuV⟩ := integrable_and_integral_sliceMeasure (w := fun J E => rhoV a E J)
    (fun J => measurable_rhoV a J) (fun J _ hE => (rhoV_pos ha hE).le) hX_cont.measurable
    hXV_int hXV_sum
  -- 2. `sigmaGe2Pos a` and `sigmaGe2Neg a`
  have hpos_m : ∀ J : ℤ, Measurable fun E : ℝ => rhoSigTailPos a E J :=
    fun J => (measurable_rhoSigTailReal a J).max measurable_const
  have hneg_m : ∀ J : ℤ, Measurable fun E : ℝ => rhoSigTailNeg a E J :=
    fun J => (measurable_rhoSigTailReal a J).neg.max measurable_const
  have hSp_exp_int : ∀ J : ℤ, IntegrableOn
      (fun E : ℝ => Real.exp (-(2 * π * δ) * E) * rhoSigTailPos a E J) (Ioi |(J : ℝ)|) := fun J =>
    (hS_int J).mono'
      (((by fun_prop : Continuous fun E : ℝ => Real.exp (-(2 * π * δ) * E)).measurable.mul
        (hpos_m J)).aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with E _
          unfold rhoSigTailPos
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (le_max_right _ _))]
          exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (Real.exp_pos _).le)
  have hSn_exp_int : ∀ J : ℤ, IntegrableOn
      (fun E : ℝ => Real.exp (-(2 * π * δ) * E) * rhoSigTailNeg a E J) (Ioi |(J : ℝ)|) := fun J =>
    (hS_int J).mono'
      (((by fun_prop : Continuous fun E : ℝ => Real.exp (-(2 * π * δ) * E)).measurable.mul
        (hneg_m J)).aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with E _
          unfold rhoSigTailNeg
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (le_max_right _ _))]
          exact mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _)) (Real.exp_pos _).le)
  have hSp_exp_sum : Summable fun J : ℤ =>
      ∫ E in Ioi |(J : ℝ)|, Real.exp (-(2 * π * δ) * E) * rhoSigTailPos a E J :=
    hS_sum.of_nonneg_of_le
      (fun J => setIntegral_nonneg measurableSet_Ioi fun _ _ =>
        mul_nonneg (Real.exp_pos _).le (le_max_right _ _))
      (fun J => setIntegral_mono_on (hSp_exp_int J) (hS_int J) measurableSet_Ioi fun E _ =>
        mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (Real.exp_pos _).le)
  have hSn_exp_sum : Summable fun J : ℤ =>
      ∫ E in Ioi |(J : ℝ)|, Real.exp (-(2 * π * δ) * E) * rhoSigTailNeg a E J :=
    hS_sum.of_nonneg_of_le
      (fun J => setIntegral_nonneg measurableSet_Ioi fun _ _ =>
        mul_nonneg (Real.exp_pos _).le (le_max_right _ _))
      (fun J => setIntegral_mono_on (hSn_exp_int J) (hS_int J) measurableSet_Ioi fun E _ =>
        mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _)) (Real.exp_pos _).le)
  obtain ⟨hXSp_int, hXSp_sum⟩ := hslice_dom hpos_m (fun _ _ _ => le_max_right _ _) hSp_exp_int hSp_exp_sum
  obtain ⟨hXSn_int, hXSn_sum⟩ := hslice_dom hneg_m (fun _ _ _ => le_max_right _ _) hSn_exp_int hSn_exp_sum
  obtain ⟨hi_Sp, heq_Sp⟩ := integrable_and_integral_sliceMeasure hpos_m
    (fun _ _ _ => le_max_right _ _) hX_cont.measurable hXSp_int hXSp_sum
  obtain ⟨hi_Sn, heq_Sn⟩ := integrable_and_integral_sliceMeasure hneg_m
    (fun _ _ _ => le_max_right _ _) hX_cont.measurable hXSn_int hXSn_sum
  -- 3. `narainBeff a` (from `narain_crossing`)
  obtain ⟨hi_B, hB_zero⟩ := narain_crossing a hL hR
  obtain ⟨hi_Beff, heq_Beff⟩ :=
    integrable_and_integral_narainBeff_of_narainB (by linarith) hX_cont hi_B
  have hi_11 : Integrable X (Measure.dirac ((1 : ℝ), (1 : ℝ))) := integrable_dirac (by simp)
  -- Assemble `muRefPos` and `muRefNeg`
  change Integrable X (nuV a) at hi_nuV
  change ∫ p : ℝ × ℝ, X p ∂(nuV a) = _ at heq_nuV
  change Integrable X (sigmaGe2Pos a) at hi_Sp
  change ∫ p : ℝ × ℝ, X p ∂(sigmaGe2Pos a) = _ at heq_Sp
  change Integrable X (sigmaGe2Neg a) at hi_Sn
  change ∫ p : ℝ × ℝ, X p ∂(sigmaGe2Neg a) = _ at heq_Sn
  have hi_pos : Integrable X (muRefPos a) := (hi_nuV.add_measure hi_Beff).add_measure hi_Sp
  have hi_neg : Integrable X (muRefNeg a) := hi_Sn.add_measure hi_11
  refine ⟨hi_pos, hi_neg, ?_⟩
  change ∫ p : ℝ × ℝ, X p ∂(nuV a + narainBeff a + sigmaGe2Pos a) -
      ∫ p : ℝ × ℝ, X p ∂(sigmaGe2Neg a + Measure.dirac ((1 : ℝ), (1 : ℝ))) =
    -spinThermalXVac a βL βR
  rw [integral_add_measure (hi_nuV.add_measure hi_Beff) hi_Sp,
    integral_add_measure hi_nuV hi_Beff,
    integral_add_measure hi_Sn hi_11,
    integral_dirac' X ((1 : ℝ), (1 : ℝ)) hX_cont.stronglyMeasurable,
    heq_Beff, hB_zero, heq_nuV, heq_Sp, heq_Sn]
  -- Combine the three `tsum`s into the Poincare crossing identity
  have hsV : Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|, X (sliceMap J E) * rhoV a E J :=
    Summable.of_norm (hXV_sum.of_nonneg_of_le (fun _ => norm_nonneg _) fun J => by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volume.restrict (Ioi |(J : ℝ)|))
          (fun E => X (sliceMap J E) * rhoV a E J))
  have hsSp : Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|, X (sliceMap J E) * rhoSigTailPos a E J :=
    Summable.of_norm (hXSp_sum.of_nonneg_of_le (fun _ => norm_nonneg _) fun J => by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volume.restrict (Ioi |(J : ℝ)|))
          (fun E => X (sliceMap J E) * rhoSigTailPos a E J))
  have hsSn : Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|, X (sliceMap J E) * rhoSigTailNeg a E J :=
    Summable.of_norm (hXSn_sum.of_nonneg_of_le (fun _ => norm_nonneg _) fun J => by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volume.restrict (Ioi |(J : ℝ)|))
          (fun E => X (sliceMap J E) * rhoSigTailNeg a E J))
  have hpoinc_sum :
      (∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|, X (sliceMap J E) * rhoV a E J) +
        (∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|, X (sliceMap J E) * rhoSigTailPos a E J) -
        (∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|, X (sliceMap J E) * rhoSigTailNeg a E J) =
      ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
        spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
          (rhoV a E J + rhoSigTailReal a E J) := by
    rw [← hsV.tsum_add hsSp, ← (hsV.add hsSp).tsum_sub hsSn]
    refine tsum_congr fun J => ?_
    have hadd : IntegrableOn
        (fun E : ℝ => X (sliceMap J E) * rhoV a E J + X (sliceMap J E) * rhoSigTailPos a E J)
        (Ioi |(J : ℝ)|) := (hXV_int J).add (hXSp_int J)
    rw [← integral_add (hXV_int J) (hXSp_int J), ← integral_sub hadd (hXSn_int J)]
    refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
    have hsplit_sig : rhoSigTailPos a E J - rhoSigTailNeg a E J = rhoSigTailReal a E J := by
      unfold rhoSigTailPos rhoSigTailNeg
      rcases le_total 0 (rhoSigTailReal a E J) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    dsimp only [X, sliceMap]
    linear_combination spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) * hsplit_sig
  have hcross := spinZ_vacPoincare_thermal_crossing ha hL hR
  dsimp only [X] at hpoinc_sum ⊢
  linarith

/-! ## Section 5: Milestone 1b — Exact pairing `∫ Φ dμ_ref = -Φ_vac` and `eq:L13` on `\mathcal L_{\rm odd}` -/

/-- **Unsymmetrised odd Laguerre pairing against `μ_ref` (`spinnotes:L2`(3)):**
for all `a ≥ 2` and `m, n : ℕ` with `Odd (m + n)`, `ψ_m ⊗ ψ_n` is integrable against both
`muRefPos a` and `muRefNeg a`, and
`muRefIntegral a (ψ_m ⊗ ψ_n) = -spinVacT a (ψ_m ⊗ ψ_n)`.
Proved by applying `spin_tensor_cayley_integral` to `muRefPos a` and `muRefNeg a` separately,
subtracting `spin_tensor_cayley_vac`, and applying `spin_double_coeff_zero`. -/
theorem spinZ_muRef_pairing_lagPsi {a : ℝ} (ha : 2 ≤ a) {m n : ℕ} (hmn : Odd (m + n)) :
    Integrable (fun q : ℝ × ℝ => lagPsi (1 / 2) m q.1 * lagPsi (1 / 2) n q.2) (muRefPos a) ∧
    Integrable (fun q : ℝ × ℝ => lagPsi (1 / 2) m q.1 * lagPsi (1 / 2) n q.2) (muRefNeg a) ∧
    muRefIntegral a (fun q : ℝ × ℝ => lagPsi (1 / 2) m q.1 * lagPsi (1 / 2) n q.2) =
      -spinVacT a (fun q : ℝ × ℝ => lagPsi (1 / 2) m q.1 * lagPsi (1 / 2) n q.2) := by
  set θ : ℝ := 1 / 2
  have hθ0 : 0 < θ := by norm_num [θ]
  have hθ1 : θ < 1 := by norm_num [θ]
  have hs0 : 0 < sTheta θ := sTheta_pos hθ0 hθ1
  obtain ⟨hint_pos, hint_neg⟩ := integrable_exp_muRef ha hs0
  have h0_lt : |(0 : ℝ)| < θ := by simp [θ]
  have htc_pos0 := spin_tensor_cayley_integral (B := 0) le_rfl hθ0 hθ1
    (muRefPos_spinConeB_zero a) hint_pos h0_lt h0_lt (βL := 1) (βR := 1) (by norm_num) (by norm_num)
  have htc_neg0 := spin_tensor_cayley_integral (B := 0) le_rfl hθ0 hθ1
    (muRefNeg_spinConeB_zero a) hint_neg h0_lt h0_lt (βL := 1) (βR := 1) (by norm_num) (by norm_num)
  refine ⟨htc_pos0.1 m n, htc_neg0.1 m n, ?_⟩
  let c : ℕ × ℕ → ℝ := fun p =>
    if Odd (p.1 + p.2) then
      muRefIntegral a (fun q : ℝ × ℝ => lagPsi (1 / 2) p.1 q.1 * lagPsi (1 / 2) p.2 q.2) -
        (-spinVacT a (fun q : ℝ × ℝ => lagPsi (1 / 2) p.1 q.1 * lagPsi (1 / 2) p.2 q.2))
    else 0
  have hzero : ∀ ϖL ϖR : ℝ, |ϖL| < θ → |ϖR| < θ →
      HasSum (fun p : ℕ × ℕ => c p * (ϖL ^ p.1 * ϖR ^ p.2)) 0 := by
    intro ϖL ϖR hϖL hϖR
    set βL : ℝ := (1 + ϖL) / (1 - ϖL)
    set βR : ℝ := (1 + ϖR) / (1 - ϖR)
    have hβL_pos : 0 < βL := hs0.trans (sTheta_lt_beta hθ0 hθ1 hϖL).1
    have hβR_pos : 0 < βR := hs0.trans (sTheta_lt_beta hθ0 hθ1 hϖR).1
    have h1 := (spin_tensor_cayley_integral (B := 0) le_rfl hθ0 hθ1
      (muRefPos_spinConeB_zero a) hint_pos hϖL hϖR rfl rfl).2.2
    have h2 := (spin_tensor_cayley_integral (B := 0) le_rfl hθ0 hθ1
      (muRefNeg_spinConeB_zero a) hint_neg hϖL hϖR rfl rfl).2.2
    have h3 := (spin_tensor_cayley_vac ha hθ0 hθ1 hϖL hϖR rfl rfl).2
    have hcomb := (h1.sub h2).sub h3
    have hcross := (spinZ_muRef_thermal_crossing ha hβL_pos hβR_pos).2.2
    have hrhs :
        ((∫ q : ℝ × ℝ, spinThermalX βL βR q.1 q.2 ∂(muRefPos a)) /
          (2 * (1 - ϖL) ^ (1 / 2 : ℝ) * (1 - ϖR) ^ (1 / 2 : ℝ)) -
        (∫ q : ℝ × ℝ, spinThermalX βL βR q.1 q.2 ∂(muRefNeg a)) /
          (2 * (1 - ϖL) ^ (1 / 2 : ℝ) * (1 - ϖR) ^ (1 / 2 : ℝ))) -
        (-spinThermalXVac a βL βR) /
          (2 * (1 - ϖL) ^ (1 / 2 : ℝ) * (1 - ϖR) ^ (1 / 2 : ℝ)) = 0 := by
      rw [← sub_div, ← sub_div]
      change (muRefIntegral a (fun q => spinThermalX βL βR q.1 q.2) - (-spinThermalXVac a βL βR)) / _ = 0
      rw [hcross, sub_self, zero_div]
    rw [hrhs] at hcomb
    convert hcomb using 1
    ext p
    dsimp only [c]
    unfold muRefIntegral
    split_ifs <;> ring
  have h0 := spin_double_coeff_zero hθ0 (fun x y hx hy => (hzero x y hx hy).summable) hzero m n
  dsimp only [c] at h0
  simp only [hmn, ↓reduceIte] at h0
  linarith

/-- Pairing of a swap-symmetrised odd Laguerre basis function `spinOddLaguerreBasis m n` against
`μ_ref` (`spinnotes:L2`(3)). -/
theorem spinZ_muRef_pairing_oddLagBasis {a : ℝ} (ha : 2 ≤ a) {m n : ℕ} (hmn : Odd (m + n)) :
    Integrable (spinEvalT (spinOddLaguerreBasis m n)) (muRefPos a) ∧
    Integrable (spinEvalT (spinOddLaguerreBasis m n)) (muRefNeg a) ∧
    muRefIntegral a (spinEvalT (spinOddLaguerreBasis m n)) =
      -spinPhiVac a (spinOddLaguerreBasis m n) := by
  have hnm : Odd (n + m) := by rwa [add_comm]
  obtain ⟨hp1, hn1, heq1⟩ := spinZ_muRef_pairing_lagPsi ha hmn
  obtain ⟨hp2, hn2, heq2⟩ := spinZ_muRef_pairing_lagPsi ha hnm
  have hae_pos : ∀ᵐ q ∂(muRefPos a),
      spinEvalT (spinOddLaguerreBasis m n) q =
        (1 / 2 : ℝ) * (lagPsi (1 / 2) m q.1 * lagPsi (1 / 2) n q.2 +
          lagPsi (1 / 2) n q.1 * lagPsi (1 / 2) m q.2) := by
    have hq : ∀ᵐ q ∂(muRefPos a), q ∈ spinConeB 0 := by
      have : ∀ᵐ q ∂(muRefPos a), q ∉ (spinConeB 0)ᶜ :=
        measure_eq_zero_iff_ae_notMem.mp (muRefPos_spinConeB_zero a)
      filter_upwards [this] with q hq using not_not.mp hq
    filter_upwards [hq] with q hq
    exact spinEvalT_oddLagBasis (by linarith [hq.1]) (by linarith [hq.2]) m n
  have hae_neg : ∀ᵐ q ∂(muRefNeg a),
      spinEvalT (spinOddLaguerreBasis m n) q =
        (1 / 2 : ℝ) * (lagPsi (1 / 2) m q.1 * lagPsi (1 / 2) n q.2 +
          lagPsi (1 / 2) n q.1 * lagPsi (1 / 2) m q.2) := by
    have hq : ∀ᵐ q ∂(muRefNeg a), q ∈ spinConeB 0 := by
      have : ∀ᵐ q ∂(muRefNeg a), q ∉ (spinConeB 0)ᶜ :=
        measure_eq_zero_iff_ae_notMem.mp (muRefNeg_spinConeB_zero a)
      filter_upwards [this] with q hq using not_not.mp hq
    filter_upwards [hq] with q hq
    exact spinEvalT_oddLagBasis (by linarith [hq.1]) (by linarith [hq.2]) m n
  have hip : Integrable (spinEvalT (spinOddLaguerreBasis m n)) (muRefPos a) :=
    ((hp1.add hp2).const_mul (1 / 2 : ℝ)).congr (hae_pos.mono fun _ h => h.symm)
  have hin : Integrable (spinEvalT (spinOddLaguerreBasis m n)) (muRefNeg a) :=
    ((hn1.add hn2).const_mul (1 / 2 : ℝ)).congr (hae_neg.mono fun _ h => h.symm)
  -- Vacuum linearity on the two terms
  have hvac_int := (spin_tensor_cayley_vac ha (θ := 1 / 2) (by norm_num) (by norm_num)
    (ϖL := 0) (ϖR := 0) (by norm_num) (by norm_num) (βL := 1) (βR := 1)
    (by norm_num) (by norm_num)).1
  have hvac_eq : spinPhiVac a (spinOddLaguerreBasis m n) =
      (1 / 2 : ℝ) * (spinVacT a (fun q => lagPsi (1 / 2) m q.1 * lagPsi (1 / 2) n q.2) +
        spinVacT a (fun q => lagPsi (1 / 2) n q.1 * lagPsi (1 / 2) m q.2)) := by
    unfold spinVacT spinPhiVac spinLiftTToR spinOddLaguerreBasis
    have hpt : ∀ r : ℝ × ℝ,
        (1 / 2 : ℝ) * (lagPsi (1 / 2) m (r.1 ^ 2 / 2) * lagPsi (1 / 2) n (r.2 ^ 2 / 2) +
          lagPsi (1 / 2) m (r.2 ^ 2 / 2) * lagPsi (1 / 2) n (r.1 ^ 2 / 2)) *
          spinV1 a r.1 * spinV1 a r.2 =
        (1 / 2 : ℝ) *
          (lagPsi (1 / 2) m (r.1 ^ 2 / 2) * lagPsi (1 / 2) n (r.2 ^ 2 / 2) *
              spinV1 a r.1 * spinV1 a r.2 +
            lagPsi (1 / 2) n (r.1 ^ 2 / 2) * lagPsi (1 / 2) m (r.2 ^ 2 / 2) *
              spinV1 a r.1 * spinV1 a r.2) := fun r => by ring
    simp_rw [hpt]
    rw [integral_const_mul, integral_add (hvac_int m n) (hvac_int n m)]
    ring
  refine ⟨hip, hin, ?_⟩
  unfold muRefIntegral at heq1 heq2 ⊢
  rw [integral_congr_ae hae_pos, integral_congr_ae hae_neg,
    integral_const_mul, integral_const_mul,
    integral_add hp1 hp2, integral_add hn1 hn2, hvac_eq]
  linarith

/-- **Headline (Milestone 1b, `spinnotes:L2`(3)): Exact signed-reference pairing on `\mathcal L_{\rm odd}`.**
For all `a ≥ 2` and every `Φ ∈ spinOddLagSpan`, `spinEvalT Φ` is integrable against both
`muRefPos a` and `muRefNeg a`, and
`∫ Φ dμ_ref = ∫ spinEvalT Φ dμ_ref^+ - ∫ spinEvalT Φ dμ_ref^- = -spinPhiVac a Φ`. -/
theorem spinZ_muRef_pairing_oddLagSpan {a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ}
    (hΦ : Φ ∈ spinOddLagSpan) :
    Integrable (spinEvalT Φ) (muRefPos a) ∧
    Integrable (spinEvalT Φ) (muRefNeg a) ∧
    muRefIntegral a (spinEvalT Φ) = -spinPhiVac a Φ := by
  refine Submodule.span_induction
    (p := fun f _ =>
      Integrable (spinEvalT f) (muRefPos a) ∧
      Integrable (spinEvalT f) (muRefNeg a) ∧
      muRefIntegral a (spinEvalT f) = -spinPhiVac a f)
    ?_ ?_ ?_ ?_ hΦ
  · rintro _ ⟨m, n, hmn, rfl⟩
    exact spinZ_muRef_pairing_oddLagBasis ha hmn
  · refine ⟨?_, ?_, ?_⟩
    · exact show Integrable (fun _ : ℝ × ℝ => (0 : ℝ)) (muRefPos a) from integrable_zero _ _ _
    · exact show Integrable (fun _ : ℝ × ℝ => (0 : ℝ)) (muRefNeg a) from integrable_zero _ _ _
    · simp [muRefIntegral, spinPhiVac, spinEvalT]
  · rintro f g hf hg ⟨hfp, hfn, hfeq⟩ ⟨hgp, hgn, hgeq⟩
    have hadd_eval : spinEvalT (f + g) = fun p => spinEvalT f p + spinEvalT g p := by
      ext p; rfl
    have hfTC := spinOddLagSpan_subset_SpinTestClass ha hf
    have hgTC := spinOddLagSpan_subset_SpinTestClass ha hg
    have hvac_add : spinPhiVac a (f + g) = spinPhiVac a f + spinPhiVac a g := by
      unfold spinPhiVac
      have hpt : ∀ p : ℝ × ℝ, (f + g) p * spinV1 a p.1 * spinV1 a p.2 =
          f p * spinV1 a p.1 * spinV1 a p.2 + g p * spinV1 a p.1 * spinV1 a p.2 :=
        fun p => by simp only [Pi.add_apply]; ring
      simp_rw [hpt]
      rw [integral_add (hfTC.int_vac ha) (hgTC.int_vac ha)]
      ring
    refine ⟨by rw [hadd_eval]; exact hfp.add hgp,
            by rw [hadd_eval]; exact hfn.add hgn, ?_⟩
    unfold muRefIntegral at hfeq hgeq ⊢
    rw [hadd_eval, integral_add hfp hgp, integral_add hfn hgn, hvac_add]
    linarith
  · rintro r f _ ⟨hfp, hfn, hfeq⟩
    have hsmul_eval : spinEvalT (r • f) = fun p => r * spinEvalT f p := by
      ext p; rfl
    have hvac_smul : spinPhiVac a (r • f) = r * spinPhiVac a f := by
      unfold spinPhiVac
      have hpt : ∀ p : ℝ × ℝ, (r • f) p * spinV1 a p.1 * spinV1 a p.2 =
          r * (f p * spinV1 a p.1 * spinV1 a p.2) :=
        fun p => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      simp_rw [hpt]
      rw [integral_const_mul]
      ring
    refine ⟨by rw [hsmul_eval]; exact hfp.const_mul r,
            by rw [hsmul_eval]; exact hfn.const_mul r, ?_⟩
    unfold muRefIntegral at hfeq ⊢
    rw [hsmul_eval, integral_const_mul, integral_const_mul, hvac_smul]
    linear_combination r * hfeq

/-! ## Section 6: Signed half-mass inequality `eq:L13` and conditional Milestone 2 (`L.0b`(3)) -/

/-- **Signed half-mass inequality (`spinnotes:L2`(3), `eq:L13`, abstract form):**
for any `Φ` satisfying the exact signed-reference pairing `muRefIntegral a (spinEvalT Φ) = -spinPhiVac a Φ`
and nonnegativity `0 ≤ spinEvalT Φ p` on `narOmega ∩ {t_L + t_R ≥ T}`,
`M[Φ] + Φ_vac - ∫ |Φ| d|σ_err| ≤ 2 ∫_{t_L + t_R < T} Φ_- dμ_+`. -/
theorem spinZ_eqL13_of_pairing {a T : ℝ} {Φ : ℝ × ℝ → ℝ}
    (hp : Integrable (spinEvalT Φ) (muRefPos a))
    (hn : Integrable (spinEvalT Φ) (muRefNeg a))
    (hpair : muRefIntegral a (spinEvalT Φ) = -spinPhiVac a Φ)
    (hnonneg : ∀ p : ℝ × ℝ, p ∈ narOmega → T ≤ p.1 + p.2 → 0 ≤ spinEvalT Φ p) :
    (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) + spinPhiVac a Φ -
        (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(sigmaErrAbs a)) ≤
      2 * ∫ p in {p : ℝ × ℝ | p.1 + p.2 < T}, max (-spinEvalT Φ p) 0 ∂(muPlus a) := by
  have hmuPlus : Integrable (spinEvalT Φ) (muPlus a) :=
    hp.mono_measure (Measure.le_add_right le_rfl)
  have hSigPos : Integrable (spinEvalT Φ) (sigmaErrPos a) :=
    hp.mono_measure (Measure.le_add_left le_rfl)
  have hSigNeg : Integrable (spinEvalT Φ) (sigmaErrNeg a) := hn
  have hdecomp : muRefIntegral a (spinEvalT Φ) =
      (∫ p : ℝ × ℝ, spinEvalT Φ p ∂(muPlus a)) + sigmaErrIntegral a (spinEvalT Φ) := by
    unfold muRefIntegral muRefPos muRefNeg sigmaErrIntegral
    rw [integral_add_measure hmuPlus hSigPos]
    ring
  have hsig_abs : |sigmaErrIntegral a (spinEvalT Φ)| ≤
      ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(sigmaErrAbs a) := by
    unfold sigmaErrIntegral sigmaErrAbs
    rw [integral_add_measure hSigPos.abs hSigNeg.abs]
    calc |∫ p, spinEvalT Φ p ∂(sigmaErrPos a) - ∫ p, spinEvalT Φ p ∂(sigmaErrNeg a)|
        ≤ |∫ p, spinEvalT Φ p ∂(sigmaErrPos a)| + |∫ p, spinEvalT Φ p ∂(sigmaErrNeg a)| :=
          abs_sub _ _
      _ ≤ (∫ p, |spinEvalT Φ p| ∂(sigmaErrPos a)) + (∫ p, |spinEvalT Φ p| ∂(sigmaErrNeg a)) :=
          add_le_add
            (by simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (μ := sigmaErrPos a) (spinEvalT Φ))
            (by simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (μ := sigmaErrNeg a) (spinEvalT Φ))
  have h2neg :
      (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) - (∫ p : ℝ × ℝ, spinEvalT Φ p ∂(muPlus a)) =
        2 * ∫ p : ℝ × ℝ, max (-spinEvalT Φ p) 0 ∂(muPlus a) := by
    have hpt : ∀ p : ℝ × ℝ, |spinEvalT Φ p| - spinEvalT Φ p = 2 * max (-spinEvalT Φ p) 0 := by
      intro p
      rcases le_total 0 (spinEvalT Φ p) with h | h
      · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
      · rw [abs_of_nonpos h, max_eq_left (by linarith)]; ring
    rw [← integral_sub hmuPlus.abs hmuPlus, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall hpt)
  have hsupp : ∫ p : ℝ × ℝ, max (-spinEvalT Φ p) 0 ∂(muPlus a) =
      ∫ p in {p : ℝ × ℝ | p.1 + p.2 < T}, max (-spinEvalT Φ p) 0 ∂(muPlus a) := by
    have hs : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 < T} :=
      measurableSet_lt (measurable_fst.add measurable_snd) measurable_const
    rw [← integral_indicator hs]
    refine integral_congr_ae ?_
    have hnar : ∀ᵐ p ∂(muPlus a), p ∈ narOmega := by
      have : ∀ᵐ p ∂(muPlus a), p ∉ narOmegaᶜ :=
        measure_eq_zero_iff_ae_notMem.mp (muPlus_omega a)
      filter_upwards [this] with p hp using not_not.mp hp
    filter_upwards [hnar] with p hp
    by_cases hlt : p.1 + p.2 < T
    · rw [Set.indicator_of_mem hlt]
    · rw [Set.indicator_of_notMem hlt]
      exact max_eq_right (neg_nonpos.mpr (hnonneg p hp (not_lt.mp hlt)))
  have hbound : -sigmaErrIntegral a (spinEvalT Φ) ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(sigmaErrAbs a) :=
    (neg_le_abs _).trans hsig_abs
  rw [← hsupp]
  linarith

/-- **`eq:L13` on `\mathcal L_{\rm odd}` (`spinnotes:L2`(3)):** unconditional signed half-mass
inequality for every `Φ ∈ spinOddLagSpan` (`a ≥ 2`). -/
theorem spinZ_eqL13_oddLagSpan {a T : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ}
    (hΦ : Φ ∈ spinOddLagSpan)
    (hnonneg : ∀ p : ℝ × ℝ, p ∈ narOmega → T ≤ p.1 + p.2 → 0 ≤ spinEvalT Φ p) :
    (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) + spinPhiVac a Φ -
        (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(sigmaErrAbs a)) ≤
      2 * ∫ p in {p : ℝ × ℝ | p.1 + p.2 < T}, max (-spinEvalT Φ p) 0 ∂(muPlus a) := by
  obtain ⟨hp, hn, hpair⟩ := spinZ_muRef_pairing_oddLagSpan ha hΦ
  exact spinZ_eqL13_of_pairing hp hn hpair hnonneg

/-- **Conditional Milestone 2 (`spinnotes:L0b`(3), second bullet):**
once `eq:L17` (`spinnotes:L3`(1)–(2)) supplies a constant `C_σ ≥ 0` such that
`∫ |spinEvalT Φ| d|σ_err| ≤ C_σ M[Φ]` for all `Φ ∈ SpinTestClass a`, `M_2`-density
(`spinZ_L0a_dense`) and `L.0b`(1) (`spinZ_L0b_part1`) extend `∫ Φ dμ_ref = -Φ_vac`
from `spinOddLagSpan` to all of `SpinTestClass a`. -/
theorem spinZ_muRef_pairing_of_sigmaErr_bound {a Cσ : ℝ} (ha : 2 ≤ a) (hCσ : 0 ≤ Cσ)
    (hL17 : ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      Integrable (spinEvalT Φ) (sigmaErrAbs a) ∧
      ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(sigmaErrAbs a) ≤
        Cσ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a))
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    Integrable (spinEvalT Φ) (muRefPos a) ∧
    Integrable (spinEvalT Φ) (muRefNeg a) ∧
    muRefIntegral a (spinEvalT Φ) = -spinPhiVac a Φ := by
  obtain ⟨C0, hC0, hL0b⟩ := spinZ_L0b_part1 ha
  have hΦ_plus := (hL0b hΦ).1
  have hΦ_sig := (hL17 hΦ).1
  have hΦ_sigP : Integrable (spinEvalT Φ) (sigmaErrPos a) :=
    hΦ_sig.mono_measure (Measure.le_add_right le_rfl)
  have hΦ_sigN : Integrable (spinEvalT Φ) (sigmaErrNeg a) :=
    hΦ_sig.mono_measure (Measure.le_add_left le_rfl)
  refine ⟨hΦ_plus.add_measure hΦ_sigP, hΦ_sigN, ?_⟩
  -- Prove `|muRefIntegral a (spinEvalT Φ) + spinPhiVac a Φ| < ε` for every `ε > 0`
  suffices hzero : ∀ ε : ℝ, 0 < ε → |muRefIntegral a (spinEvalT Φ) + spinPhiVac a Φ| < ε by
    have hle : |muRefIntegral a (spinEvalT Φ) + spinPhiVac a Φ| ≤ 0 :=
      le_of_forall_pos_le_add fun ε hε => by linarith [hzero ε hε]
    have habs0 : |muRefIntegral a (spinEvalT Φ) + spinPhiVac a Φ| = 0 :=
      le_antisymm hle (abs_nonneg _)
    linarith [abs_eq_zero.mp habs0]
  intro ε hε
  set K : ℝ := (1 + Cσ) * C0 + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  obtain ⟨Ψ, hΨ_span, hM2⟩ := spinZ_L0a_dense ha hΦ (show 0 < ε / K by positivity)
  have hΨ_TC : SpinTestClass a Ψ := spinOddLagSpan_subset_SpinTestClass ha hΨ_span
  have hdiff_TC : SpinTestClass a (Φ - Ψ) := spinTestClass_sub ha hΦ hΨ_TC
  obtain ⟨hΨp, hΨn, hΨeq⟩ := spinZ_muRef_pairing_oddLagSpan ha hΨ_span
  have hdiff_eval : spinEvalT (Φ - Ψ) = fun p => spinEvalT Φ p - spinEvalT Ψ p := by
    ext p; rfl
  have hdiff_pair : muRefIntegral a (spinEvalT Φ) + spinPhiVac a Φ =
      muRefIntegral a (spinEvalT (Φ - Ψ)) + spinPhiVac a (Φ - Ψ) := by
    have hΦp : Integrable (spinEvalT Φ) (muRefPos a) := hΦ_plus.add_measure hΦ_sigP
    have hΦn : Integrable (spinEvalT Φ) (muRefNeg a) := hΦ_sigN
    have hmu_sub : muRefIntegral a (spinEvalT (Φ - Ψ)) =
        muRefIntegral a (spinEvalT Φ) - muRefIntegral a (spinEvalT Ψ) := by
      unfold muRefIntegral
      rw [hdiff_eval, integral_sub hΦp hΨp, integral_sub hΦn hΨn]
      ring
    have hvac_sub : spinPhiVac a (Φ - Ψ) = spinPhiVac a Φ - spinPhiVac a Ψ := by
      unfold spinPhiVac
      have hpt : ∀ p : ℝ × ℝ, (Φ - Ψ) p * spinV1 a p.1 * spinV1 a p.2 =
          Φ p * spinV1 a p.1 * spinV1 a p.2 - Ψ p * spinV1 a p.1 * spinV1 a p.2 :=
        fun p => by simp only [Pi.sub_apply]; ring
      simp_rw [hpt]
      rw [integral_sub (hΦ.int_vac ha) (hΨ_TC.int_vac ha)]
      ring
    rw [hmu_sub, hvac_sub, hΨeq]
    ring
  -- Bound `|muRefIntegral a (spinEvalT (Φ - Ψ))| ≤ (1 + Cσ) * C0 * M_2[Φ - Ψ]`
  obtain ⟨hd_plus, hd_plus_abs, hd_plus_le⟩ := hL0b hdiff_TC
  obtain ⟨hd_sig, hd_sig_le⟩ := hL17 hdiff_TC
  have hd_sigP : Integrable (spinEvalT (Φ - Ψ)) (sigmaErrPos a) :=
    hd_sig.mono_measure (Measure.le_add_right le_rfl)
  have hd_sigN : Integrable (spinEvalT (Φ - Ψ)) (sigmaErrNeg a) :=
    hd_sig.mono_measure (Measure.le_add_left le_rfl)
  have hmu_bd : |muRefIntegral a (spinEvalT (Φ - Ψ))| ≤
      (1 + Cσ) * C0 * spinM2 a (Φ - Ψ) := by
    have h1 : |muRefIntegral a (spinEvalT (Φ - Ψ))| ≤
        (∫ p, |spinEvalT (Φ - Ψ) p| ∂(muPlus a)) +
          ∫ p, |spinEvalT (Φ - Ψ) p| ∂(sigmaErrAbs a) := by
      unfold muRefIntegral muRefPos muRefNeg sigmaErrAbs
      rw [integral_add_measure hd_plus hd_sigP, integral_add_measure hd_sigP.abs hd_sigN.abs]
      have ha1 : |∫ p, spinEvalT (Φ - Ψ) p ∂(muPlus a)| ≤
          ∫ p, |spinEvalT (Φ - Ψ) p| ∂(muPlus a) := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := muPlus a) (spinEvalT (Φ - Ψ))
      have ha2 : |∫ p, spinEvalT (Φ - Ψ) p ∂(sigmaErrPos a)| ≤
          ∫ p, |spinEvalT (Φ - Ψ) p| ∂(sigmaErrPos a) := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := sigmaErrPos a) (spinEvalT (Φ - Ψ))
      have ha3 : |∫ p, spinEvalT (Φ - Ψ) p ∂(sigmaErrNeg a)| ≤
          ∫ p, |spinEvalT (Φ - Ψ) p| ∂(sigmaErrNeg a) := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := sigmaErrNeg a) (spinEvalT (Φ - Ψ))
      have htri : |(∫ p, spinEvalT (Φ - Ψ) p ∂(muPlus a)) +
            (∫ p, spinEvalT (Φ - Ψ) p ∂(sigmaErrPos a)) -
            (∫ p, spinEvalT (Φ - Ψ) p ∂(sigmaErrNeg a))| ≤
          |∫ p, spinEvalT (Φ - Ψ) p ∂(muPlus a)| +
            |∫ p, spinEvalT (Φ - Ψ) p ∂(sigmaErrPos a)| +
            |∫ p, spinEvalT (Φ - Ψ) p ∂(sigmaErrNeg a)| := by
        exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    calc |muRefIntegral a (spinEvalT (Φ - Ψ))|
        ≤ (∫ p, |spinEvalT (Φ - Ψ) p| ∂(muPlus a)) +
            Cσ * ∫ p, |spinEvalT (Φ - Ψ) p| ∂(muPlus a) := by linarith
      _ = (1 + Cσ) * ∫ p, |spinEvalT (Φ - Ψ) p| ∂(muPlus a) := by ring
      _ ≤ (1 + Cσ) * (C0 * spinM2 a (Φ - Ψ)) :=
          mul_le_mul_of_nonneg_left hd_plus_le (by linarith)
      _ = (1 + Cσ) * C0 * spinM2 a (Φ - Ψ) := by ring
  have hvac_bd : |spinPhiVac a (Φ - Ψ)| ≤ spinM2 a (Φ - Ψ) := by
    unfold spinPhiVac spinM2
    rw [abs_neg]
    have hnorm : |∫ p : ℝ × ℝ, (Φ - Ψ) p * spinV1 a p.1 * spinV1 a p.2| ≤
        ∫ p : ℝ × ℝ, |(Φ - Ψ) p * spinV1 a p.1 * spinV1 a p.2| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun p : ℝ × ℝ => (Φ - Ψ) p * spinV1 a p.1 * spinV1 a p.2)
    refine hnorm.trans_eq (integral_congr_ae (Eventually.of_forall fun p => ?_))
    dsimp only
    rw [abs_mul, abs_mul, abs_of_nonneg (spinV1_nonneg ha p.1),
      abs_of_nonneg (spinV1_nonneg ha p.2)]
  rw [hdiff_pair]
  calc |muRefIntegral a (spinEvalT (Φ - Ψ)) + spinPhiVac a (Φ - Ψ)|
      ≤ |muRefIntegral a (spinEvalT (Φ - Ψ))| + |spinPhiVac a (Φ - Ψ)| := abs_add_le _ _
    _ ≤ (1 + Cσ) * C0 * spinM2 a (Φ - Ψ) + spinM2 a (Φ - Ψ) := add_le_add hmu_bd hvac_bd
    _ = K * spinM2 a (Φ - Ψ) := by dsimp only [K]; ring
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hM2 hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-! ## Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.psiVacDiff_eq_chiral_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.psiVacDiff_eq_chiral_exp

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.poincareSum_psiVacDiff_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.poincareSum_psiVacDiff_smul

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.rhoSig_zero_eq_sum_rhoABTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.rhoSig_zero_eq_sum_rhoABTerm

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.rhoSig_one_eq_rhoV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.rhoSig_one_eq_rhoV

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.rhoV_add_rhoSigTail_eq_sum_rhoAB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.rhoV_add_rhoSigTail_eq_sum_rhoAB

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.poincareSum_psiVacDiff_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.poincareSum_psiVacDiff_expansion

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_vacPoincare_thermal_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_vacPoincare_thermal_crossing

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_muRef_thermal_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_muRef_thermal_crossing

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_muRef_pairing_lagPsi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_muRef_pairing_lagPsi

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_muRef_pairing_oddLagSpan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_muRef_pairing_oddLagSpan

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL13_oddLagSpan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL13_oddLagSpan

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_muRef_pairing_of_sigmaErr_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_muRef_pairing_of_sigmaErr_bound

end FormalResearch.ModularBootstrap.Spin.SpinZ
