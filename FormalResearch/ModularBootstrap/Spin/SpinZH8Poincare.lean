module

public import FormalResearch.ModularBootstrap.Poincare.CrossingContinuation
public import FormalResearch.ModularBootstrap.Spin.SpinZDensityF11
public import FormalResearch.ModularBootstrap.Spin.SpinZH8Shift
public import FormalResearch.ModularBootstrap.Spin.SpinDTensorCayley
public import FormalResearch.ModularBootstrap.Spin.SpinZL0aCayley

/-!
# SPIN-Z Part B (P6b, milestones 1–2): Eight-term Poincare seed, `eq:L4` density bridge, and real-`b` `eq:L3` on `\mathcal L_{\rm odd}`

Paper II, `spinning_integer_poincare.tex`, Section `isl:F1` (`eq:L1`–`eq:L4`), and
`spinning_integer_liouville.tex`, `spinnotes:L0b`(3).
Design: `FormalResearch/ModularBootstrap/POINCARE_LAYER_DESIGN.md` (§1 table row "SPIN-Z `eq:L3` & 2.1d", §2 P6b, §3a).

1. **Eight-term seed & `eq:L4` density bridge.** The seed
   `psi8 a N M j b τ = ∑_{eL, eR ∈ {0, 1}} (-1)^{eL + eR} psiAB (2ab² + j + N eL) (2ab² + N eR) M (j + N(eL - eR)) τ`
   equals the chiral product `√y q^{2ab²+j} q̄^{2ab²} (1 - q^N)(1 - q̄^N)(1 - e^{-4πMy})` (`psi8_eq_chiral_exp`,
   `eq:L1`). Its `rhoABTerm` combination equals `rhoC` (`rhoC_eq_sum_rhoABTerm`, `eq:L4`), and its `rhoAB`
   combination equals `rhoTot` on `E > |J|` (`rhoTot_eq_sum_rhoAB`). Linearity of `poincareSum` transfers
   `SL(2, ℤ)`-invariance (`poincareSum_psi8_smul`) and the Fourier–Laplace expansion (`poincareSum_psi8_expansion`)
   from `Poincare.Unfolding`.
2. **Thermal crossing.** Applying `Poincare.elementary_poincare_crossing` termwise gives the complex-temperature
   crossing identity for `rhoTot` (`spinZ_h8_thermal_crossing`) and its real-`b`, real-temperature specialisation
   in `h8ShiftOp` form (`spinZ_h8_thermal_crossing_real`).
3. **Real-`b` pairing `eq:L3` on `\mathcal L_{\rm odd}`.** Expanding `spinThermalX` via `spin_tensor_cayley_hasSum`
   (`SpinDTensorCayley`) at `θ = 1/2`, interchanging sum and integral/row-sum by exponential domination of `rhoTot`,
   and extracting coefficients via `spin_double_coeff_zero` proves `eq:L3` on every odd Laguerre product
   (`spinZ_eqL3_lagPsi_real`), every swap-symmetrised basis function (`spinZ_eqL3_oddLagBasis_real`), and hence
   every `Φ ∈ spinOddLagSpan` (`spinZ_eqL3_oddLagSpan_real`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology ModularGroup EisensteinSeries
open scoped Real BigOperators MatrixGroups UpperHalfPlane

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.NumberTheory
open FormalResearch.ModularBootstrap.Poincare
open FormalResearch.ModularBootstrap.Spin
open FormalResearch.ModularBootstrap.LP

/-! ## Section 1: Eight-term seed `psi8` and `eq:L4` density bridge -/

/-- Left chiral parameter `A_L(e_L) = 2 a b² + j + N e_L` of the eight-term seed (`isl:F1`). -/
noncomputable def h8ParamL (a : ℝ) (N j : ℕ) (b : ℂ) (eL : ℕ) : ℂ :=
  2 * (a : ℂ) * b ^ 2 + (j : ℂ) + (N : ℂ) * (eL : ℂ)

/-- Right chiral parameter `A_R(e_R) = 2 a b² + N e_R` of the eight-term seed (`isl:F1`). -/
noncomputable def h8ParamR (a : ℝ) (N : ℕ) (b : ℂ) (eR : ℕ) : ℂ :=
  2 * (a : ℂ) * b ^ 2 + (N : ℂ) * (eR : ℂ)

/-- Integer spin `m(e_L, e_R) = j + N (e_L - e_R)` of the `(e_L, e_R)` term (`isl:F1`). -/
def h8Spin (N j eL eR : ℕ) : ℤ :=
  (j : ℤ) + (N : ℤ) * ((eL : ℤ) - (eR : ℤ))

/-- Integer-spin compatibility `A_L(e_L) - A_R(e_R) = m(e_L, e_R)` for each of the four terms. -/
lemma h8ParamL_sub_h8ParamR (a : ℝ) (N j : ℕ) (b : ℂ) (eL eR : ℕ) :
    h8ParamL a N j b eL - h8ParamR a N b eR = (h8Spin N j eL eR : ℂ) := by
  unfold h8ParamL h8ParamR h8Spin
  push_cast
  ring

/-- Eight-term Poincare seed `\widetilde\Psi^{(N,M)}_{b,j}` (`isl:F1`, `eq:L1`) written as the
signed sum of four elementary common-shift seeds `psiAB`. -/
noncomputable def psi8 (a : ℝ) (N M j : ℕ) (b : ℂ) (τ : ℍ) : ℂ :=
  ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
    (-1 : ℂ) ^ (eL + eR) *
      psiAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR) τ

/-- Chiral product form of the eight-term seed (`isl:F1`, `eq:L1`):
`psi8 a N M j b τ = √y · q^{2ab² + j} · q̄^{2ab²} · (1 - q^N) · (1 - q̄^N) · (1 - e^{-4π M y})`. -/
theorem psi8_eq_chiral_exp (a : ℝ) (N M j : ℕ) (b : ℂ) (τ : ℍ) :
    psi8 a N M j b τ =
      ((Real.sqrt τ.im : ℝ) : ℂ) *
        cexp (2 * π * I * (2 * (a : ℂ) * b ^ 2 + (j : ℂ)) * (τ : ℂ) -
          2 * π * I * (2 * (a : ℂ) * b ^ 2) * starRingEnd ℂ (τ : ℂ)) *
        (1 - cexp (2 * π * I * (N : ℂ) * (τ : ℂ))) *
        (1 - cexp (-(2 * π * I * (N : ℂ) * starRingEnd ℂ (τ : ℂ)))) *
        (((1 - Real.exp (-(4 * π * (M : ℝ) * τ.im))) : ℝ) : ℂ) := by
  unfold psi8
  simp_rw [psiAB_eq_chiral_exp (h8ParamL_sub_h8ParamR a N j b _ _) (M : ℝ) τ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  unfold h8ParamL h8ParamR
  set E0 : ℂ := 2 * π * I * (2 * (a : ℂ) * b ^ 2 + (j : ℂ)) * (τ : ℂ) -
    2 * π * I * (2 * (a : ℂ) * b ^ 2) * starRingEnd ℂ (τ : ℂ)
  set QL : ℂ := 2 * π * I * (N : ℂ) * (τ : ℂ)
  set QR : ℂ := -(2 * π * I * (N : ℂ) * starRingEnd ℂ (τ : ℂ))
  have h00 :
      2 * π * I * (2 * (a : ℂ) * b ^ 2 + (j : ℂ) + (N : ℂ) * ((0 : ℕ) : ℂ)) * (τ : ℂ) -
        2 * π * I * (2 * (a : ℂ) * b ^ 2 + (N : ℂ) * ((0 : ℕ) : ℂ)) * starRingEnd ℂ (τ : ℂ) = E0 := by
    simp only [Nat.cast_zero, mul_zero, add_zero, E0]
  have h01 :
      2 * π * I * (2 * (a : ℂ) * b ^ 2 + (j : ℂ) + (N : ℂ) * ((0 : ℕ) : ℂ)) * (τ : ℂ) -
        2 * π * I * (2 * (a : ℂ) * b ^ 2 + (N : ℂ) * ((1 : ℕ) : ℂ)) * starRingEnd ℂ (τ : ℂ) = E0 + QR := by
    simp only [Nat.cast_zero, Nat.cast_one, E0, QR]; ring
  have h10 :
      2 * π * I * (2 * (a : ℂ) * b ^ 2 + (j : ℂ) + (N : ℂ) * ((1 : ℕ) : ℂ)) * (τ : ℂ) -
        2 * π * I * (2 * (a : ℂ) * b ^ 2 + (N : ℂ) * ((0 : ℕ) : ℂ)) * starRingEnd ℂ (τ : ℂ) = E0 + QL := by
    simp only [Nat.cast_zero, Nat.cast_one, E0, QL]; ring
  have h11 :
      2 * π * I * (2 * (a : ℂ) * b ^ 2 + (j : ℂ) + (N : ℂ) * ((1 : ℕ) : ℂ)) * (τ : ℂ) -
        2 * π * I * (2 * (a : ℂ) * b ^ 2 + (N : ℂ) * ((1 : ℕ) : ℂ)) * starRingEnd ℂ (τ : ℂ) = E0 + QL + QR := by
    simp only [Nat.cast_one, E0, QL, QR]; ring
  rw [h00, h01, h10, h11, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add]
  ring

/-- `T`-periodicity of the eight-term seed `psi8`. -/
lemma psi8_T_smul (a : ℝ) (N M j : ℕ) (b : ℂ) (τ : ℍ) :
    psi8 a N M j b (T • τ) = psi8 a N M j b τ := by
  unfold psi8
  refine Finset.sum_congr rfl fun eL _ => Finset.sum_congr rfl fun eR _ => ?_
  rw [psiAB_T_smul]

/-- Absolute convergence of the Poincare sum of `psi8` (`isl:F1`(1)). -/
theorem summable_norm_liftSeed_psi8 (a : ℝ) (N M j : ℕ) (b : ℂ) (τ : ℍ) :
    Summable fun v : gammaSet 1 1 0 => ‖liftSeed (psi8 a N M j b) v τ‖ := by
  have hterm : ∀ eL ∈ Finset.range 2, ∀ eR ∈ Finset.range 2,
      Summable fun v : gammaSet 1 1 0 =>
        ‖liftSeed (psiAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR)) v τ‖ :=
    fun eL _ eR _ => summable_norm_liftSeed_psiAB _ _ (Nat.cast_nonneg M) _ τ
  have hsum : Summable fun v : gammaSet 1 1 0 =>
      ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        ‖liftSeed (psiAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR)) v τ‖ :=
    summable_sum fun eL heL => summable_sum fun eR heR => hterm eL heL eR heR
  refine hsum.of_nonneg_of_le (fun _ => norm_nonneg _) fun v => ?_
  unfold liftSeed psi8
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun eL _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun eR _ => ?_))
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- Linearity of `poincareSum` on the four-term decomposition of `psi8` (`isl:F1`, `eq:L1`). -/
theorem poincareSum_psi8_eq_sum (a : ℝ) (N M j : ℕ) (b : ℂ) (τ : ℍ) :
    poincareSum (psi8 a N M j b) τ =
      ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        (-1 : ℂ) ^ (eL + eR) *
          poincareSum (psiAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR)) τ := by
  have hsum : ∀ eL eR : ℕ, Summable fun v : gammaSet 1 1 0 =>
      (-1 : ℂ) ^ (eL + eR) *
        liftSeed (psiAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR)) v τ :=
    fun eL eR => ((summable_norm_liftSeed_psiAB _ _ (Nat.cast_nonneg M) _ τ).of_norm).mul_left _
  unfold poincareSum
  have hlhs : (fun v : gammaSet 1 1 0 => liftSeed (psi8 a N M j b) v τ) =
      fun v => ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        (-1 : ℂ) ^ (eL + eR) *
          liftSeed (psiAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR)) v τ := by
    ext v; rfl
  rw [hlhs, Summable.tsum_finsetSum (fun eL _ => summable_sum fun eR _ => hsum eL eR), Finset.mul_sum]
  refine Finset.sum_congr rfl fun eL _ => ?_
  rw [Summable.tsum_finsetSum (fun eR _ => hsum eL eR), Finset.mul_sum]
  refine Finset.sum_congr rfl fun eR _ => ?_
  rw [tsum_mul_left]
  ring

/-- **`SL(2, ℤ)`-invariance** of `poincareSum (psi8 a N M j b)` (`isl:F1`(1)). -/
theorem poincareSum_psi8_smul (a : ℝ) (N M j : ℕ) (b : ℂ) (g : SL(2, ℤ)) (τ : ℍ) :
    poincareSum (psi8 a N M j b) (g • τ) = poincareSum (psi8 a N M j b) τ :=
  poincareSum_smul (psi8_T_smul a N M j b) g τ

/-- Pointwise identification of `commonShiftDelta` with `SpinZDensity.deltaC`. -/
lemma commonShiftDelta_eq_deltaC (a : ℝ) (N M : ℕ) (c : ℕ+) (j : ℕ) (b : ℂ) (E : ℝ) (J : ℤ)
    (eL eR : ℕ) :
    commonShiftDelta (c : ℝ) (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) E (J : ℝ) =
      deltaC a N M c j b E J eL eR := by
  unfold commonShiftDelta deltaC deltaA h8ParamL h8ParamR
  have h1 : (((E + (J : ℝ)) / 2 : ℝ) : ℂ) = (((E + (J : ℝ)) : ℝ) : ℂ) / 2 := by push_cast; ring
  have h2 : (((E - (J : ℝ)) / 2 : ℝ) : ℂ) = (((E - (J : ℝ)) : ℝ) : ℂ) / 2 := by push_cast; ring
  have hL : 2 * (a : ℂ) * b ^ 2 + (j : ℂ) + (N : ℂ) * (eL : ℂ) =
      2 * (a : ℂ) * b ^ 2 + (((j : ℝ) + (N : ℝ) * (eL : ℝ) : ℝ) : ℂ) := by push_cast; ring
  have hR : 2 * (a : ℂ) * b ^ 2 + (N : ℂ) * (eR : ℂ) =
      2 * (a : ℂ) * b ^ 2 + (((N : ℝ) * (eR : ℝ) : ℝ) : ℂ) := by push_cast; ring
  have hLM : 2 * (a : ℂ) * b ^ 2 + (j : ℂ) + (N : ℂ) * (eL : ℂ) + ((M : ℝ) : ℂ) =
      2 * (a : ℂ) * b ^ 2 + (((j : ℝ) + (N : ℝ) * (eL : ℝ) : ℝ) : ℂ) + ((M : ℝ) : ℂ) := by
    rw [hL]
  have hRM : 2 * (a : ℂ) * b ^ 2 + (N : ℂ) * (eR : ℂ) + ((M : ℝ) : ℂ) =
      2 * (a : ℂ) * b ^ 2 + (((N : ℝ) * (eR : ℝ) : ℝ) : ℂ) + ((M : ℝ) : ℂ) := by
    rw [hR]
  rw [h1, h2, hLM, hRM, hL, hR]

/-- **Single-modulus density bridge (`isl:F1`(1), `eq:L4`):** the existing `SpinZDensity.rhoC`
equals the signed four-term sum of `Poincare.rhoABTerm`. -/
theorem rhoC_eq_sum_rhoABTerm (a : ℝ) (N M : ℕ) (c : ℕ+) (j : ℕ) (b : ℂ) (E : ℝ) (J : ℤ) :
    rhoC a N M c j b E J =
      ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        (-1 : ℂ) ^ (eL + eR) *
          rhoABTerm c (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR) E J := by
  unfold rhoC rhoABTerm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun eL _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun eR _ => ?_
  rw [commonShiftDelta_eq_deltaC]
  unfold h8Spin
  ring

/-- Equivalence `ℕ ≃ ℕ+` used to align `rhoTot` (`∑' n : ℕ, rhoC ... n.succPNat`) with `rhoAB`
(`∑' c : ℕ+, rhoABTerm c ...`). -/
private def natEquivPNat : ℕ ≃ ℕ+ where
  toFun := Nat.succPNat
  invFun := fun c => (c : ℕ) - 1
  left_inv := fun n => by simp [Nat.succPNat]
  right_inv := fun c => PNat.eq (by have := c.pos; simp [Nat.succPNat]; omega)

/-- **Total-density bridge (`isl:F1`(1), `eq:L4`):** for every `E > |J|`, the existing total density
`SpinZDensityF11.rhoTot` equals the signed four-term sum of `Poincare.rhoAB`. -/
theorem rhoTot_eq_sum_rhoAB (a : ℝ) (N M : ℕ) (j : ℕ) (b : ℂ) {E : ℝ} {J : ℤ}
    (hE : |(J : ℝ)| < E) :
    rhoTot a N M j b E J =
      ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        (-1 : ℂ) ^ (eL + eR) *
          rhoAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR) E J := by
  have hsum : ∀ eL eR : ℕ, Summable fun c : ℕ+ =>
      (-1 : ℂ) ^ (eL + eR) *
        rhoABTerm c (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR) E J :=
    fun eL eR => ((summable_norm_rhoABTerm _ _ (Nat.cast_nonneg M) _ J hE).of_norm).mul_left _
  unfold rhoTot rhoAB
  have hreidx : (∑' n : ℕ, rhoC a N M n.succPNat j b E J) = ∑' c : ℕ+, rhoC a N M c j b E J :=
    natEquivPNat.tsum_eq (fun c : ℕ+ => rhoC a N M c j b E J)
  rw [hreidx]
  simp_rw [rhoC_eq_sum_rhoABTerm]
  rw [Summable.tsum_finsetSum (fun eL _ => summable_sum fun eR _ => hsum eL eR)]
  refine Finset.sum_congr rfl fun eL _ => ?_
  rw [Summable.tsum_finsetSum (fun eR _ => hsum eL eR)]
  refine Finset.sum_congr rfl fun eR _ => tsum_mul_left

/-- Helper: finite sums of integrable functions are integrable. -/
private lemma integrableOn_finset_sum {ι E : Type*} [NormedAddCommGroup E] {s : Finset ι}
    {S : Set ℝ} {f : ι → ℝ → E} (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    IntegrableOn (fun x => ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

/-- Helper: Bochner integral commutes with finite sums. -/
private lemma setIntegral_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {S : Set ℝ} {f : ι → ℝ → E} (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    (∫ x in S, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in S, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 : IntegrableOn (fun x => ∑ i ∈ s, f i x) S :=
      integrableOn_finset_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq, integral_add h1 h2, Finset.sum_insert ha, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- **Fourier–Laplace expansion of the eight-term Poincare series (`isl:F1`(1), `eq:L1`, `eq:L4`):**
`P[psi8](τ) = psi8(τ) + √y ∑_{J ∈ ℤ} e^{2πi J x} ∫_{|J|}^∞ e^{-2πyE} rhoTot(E, J) dE`. -/
theorem poincareSum_psi8_expansion (a : ℝ) (N M j : ℕ) (b : ℂ) (τ : ℍ) :
    poincareSum (psi8 a N M j b) τ =
      psi8 a N M j b τ +
        ((Real.sqrt τ.im : ℝ) : ℂ) *
          ∑' J : ℤ,
            cexp (2 * π * I * (J : ℂ) * (τ.re : ℂ)) *
              ∫ E in Ioi |(J : ℝ)|,
                cexp (-(2 * π * (τ.im : ℂ)) * (E : ℂ)) * rhoTot a N M j b E J := by
  rw [poincareSum_psi8_eq_sum]
  simp_rw [elementary_poincare_expansion (h8ParamL_sub_h8ParamR a N j b _ _) (Nat.cast_nonneg M) τ]
  have hsplit :
      (∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        (-1 : ℂ) ^ (eL + eR) *
          (psiAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR) τ +
            ((Real.sqrt τ.im : ℝ) : ℂ) *
              ∑' J : ℤ, cexp (2 * π * I * (J : ℂ) * (τ.re : ℂ)) *
                ∫ E in Ioi |(J : ℝ)|, cexp (-(2 * π * (τ.im : ℂ)) * (E : ℂ)) *
                  rhoAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR) E J)) =
      psi8 a N M j b τ +
        ((Real.sqrt τ.im : ℝ) : ℂ) *
          ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
            ∑' J : ℤ, (-1 : ℂ) ^ (eL + eR) *
              (cexp (2 * π * I * (J : ℂ) * (τ.re : ℂ)) *
                ∫ E in Ioi |(J : ℝ)|, cexp (-(2 * π * (τ.im : ℂ)) * (E : ℂ)) *
                  rhoAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR) E J) := by
    unfold psi8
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
            rhoAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR) E J) :=
    fun eL eR =>
      ((summable_norm_fourier_laplace_rhoAB _ _ (Nat.cast_nonneg M) _ τ).of_norm).mul_left _
  have hsumL : ∀ eL : ℕ,
      (∑ eR ∈ Finset.range 2, ∑' J : ℤ, (-1 : ℂ) ^ (eL + eR) *
        (cexp (2 * π * I * (J : ℂ) * (τ.re : ℂ)) *
          ∫ E in Ioi |(J : ℝ)|, cexp (-(2 * π * (τ.im : ℂ)) * (E : ℂ)) *
            rhoAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR) E J)) =
      ∑' J : ℤ, ∑ eR ∈ Finset.range 2, (-1 : ℂ) ^ (eL + eR) *
        (cexp (2 * π * I * (J : ℂ) * (τ.re : ℂ)) *
          ∫ E in Ioi |(J : ℝ)|, cexp (-(2 * π * (τ.im : ℂ)) * (E : ℂ)) *
            rhoAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR) E J) :=
    fun eL => (Summable.tsum_finsetSum (fun eR _ => hsumJ eL eR)).symm
  simp_rw [hsumL]
  rw [← Summable.tsum_finsetSum (fun eL _ => summable_sum fun eR _ => hsumJ eL eR)]
  refine tsum_congr fun J => ?_
  have hint : ∀ eL eR : ℕ, IntegrableOn
      (fun E : ℝ => (-1 : ℂ) ^ (eL + eR) * (cexp (-(2 * π * (τ.im : ℂ)) * (E : ℂ)) *
        rhoAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR) E J))
      (Ioi |(J : ℝ)|) :=
    fun eL eR => (integrableOn_laplace_rhoAB τ.im_pos _ _ (Nat.cast_nonneg M) _ J).const_mul _
  have hpull :
      (∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2, (-1 : ℂ) ^ (eL + eR) *
        (cexp (2 * π * I * (J : ℂ) * (τ.re : ℂ)) *
          ∫ E in Ioi |(J : ℝ)|, cexp (-(2 * π * (τ.im : ℂ)) * (E : ℂ)) *
            rhoAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR) E J)) =
      cexp (2 * π * I * (J : ℂ) * (τ.re : ℂ)) *
        ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
          ∫ E in Ioi |(J : ℝ)|, (-1 : ℂ) ^ (eL + eR) *
            (cexp (-(2 * π * (τ.im : ℂ)) * (E : ℂ)) *
              rhoAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR) E J) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun eL _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun eR _ => ?_
    rw [integral_const_mul]; ring
  rw [hpull]
  congr 1
  simp_rw [← setIntegral_finset_sum (fun eR _ => hint _ eR)]
  rw [← setIntegral_finset_sum (fun eL _ => integrableOn_finset_sum (fun eR _ => hint eL eR))]
  refine setIntegral_congr_fun measurableSet_Ioi fun E hE => ?_
  rw [rhoTot_eq_sum_rhoAB a N M j b (mem_Ioi.mp hE), Finset.mul_sum]
  refine Finset.sum_congr rfl fun eL _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun eR _ => by ring

/-! ## Section 2: Measurability, exponential bounds, and thermal crossing for `rhoTot` -/

/-- Measurability of `E ↦ rhoTot a N M j b E J` on `Ioi |J|`. -/
lemma aestronglyMeasurable_rhoTot (a : ℝ) (N M j : ℕ) (b : ℂ) (J : ℤ) :
    AEStronglyMeasurable (fun E : ℝ => rhoTot a N M j b E J) (volume.restrict (Ioi |(J : ℝ)|)) := by
  have hsum : AEStronglyMeasurable
      (fun E : ℝ => ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        (-1 : ℂ) ^ (eL + eR) *
          rhoAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR) E J)
      (volume.restrict (Ioi |(J : ℝ)|)) :=
    Finset.aestronglyMeasurable_fun_sum _ fun eL _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun eR _ =>
        aestronglyMeasurable_const.mul
          (aestronglyMeasurable_rhoAB _ _ (Nat.cast_nonneg M) _ J)
  refine hsum.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
  exact (rhoTot_eq_sum_rhoAB a N M j b (mem_Ioi.mp hE)).symm

/-- Pointwise norm bound `‖rhoTot‖ ≤ ∑_{eL, eR} ‖rhoAB‖` on `E > |J|`. -/
lemma norm_rhoTot_le_sum_norm_rhoAB (a : ℝ) (N M j : ℕ) (b : ℂ) {E : ℝ} {J : ℤ}
    (hE : |(J : ℝ)| < E) :
    ‖rhoTot a N M j b E J‖ ≤
      ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        ‖rhoAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR) E J‖ := by
  rw [rhoTot_eq_sum_rhoAB a N M j b hE]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun eL _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun eR _ => ?_))
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- Exponentially weighted row integrability of `rhoTot` for any decay rate `α > 0`. -/
theorem integrableOn_exp_mul_norm_rhoTot (a : ℝ) (N M j : ℕ) (b : ℂ) {α : ℝ} (hα : 0 < α) (J : ℤ) :
    IntegrableOn (fun E : ℝ => Real.exp (-α * E) * ‖rhoTot a N M j b E J‖) (Ioi |(J : ℝ)|) := by
  have hAB : ∀ eL eR : ℕ, IntegrableOn
      (fun E : ℝ => Real.exp (-α * E) *
        ‖rhoAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR) E J‖)
      (Ioi |(J : ℝ)|) := by
    intro eL eR
    obtain ⟨ρA, hρA⟩ : ∃ w : ℂ, w ^ 2 = h8ParamL a N j b eL :=
      ⟨_ ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow _ 2⟩
    obtain ⟨ρB, hρB⟩ : ∃ w : ℂ, w ^ 2 = h8ParamR a N b eR :=
      ⟨_ ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow _ 2⟩
    exact (integrableOn_and_integral_exp_mul_norm_rhoAB_le hρA hρB (Nat.cast_nonneg M) hα _ J).1
  have hdom : IntegrableOn
      (fun E : ℝ => ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        Real.exp (-α * E) *
          ‖rhoAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR) E J‖)
      (Ioi |(J : ℝ)|) :=
    integrableOn_finset_sum fun eL _ => integrableOn_finset_sum fun eR _ => hAB eL eR
  refine hdom.mono' (((by fun_prop : Continuous fun E : ℝ => Real.exp (-α * E)).aestronglyMeasurable).mul
    (aestronglyMeasurable_rhoTot a N M j b J).norm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
  rw [Real.norm_of_nonneg (by positivity)]
  calc Real.exp (-α * E) * ‖rhoTot a N M j b E J‖
      ≤ Real.exp (-α * E) * ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
          ‖rhoAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR) E J‖ :=
        mul_le_mul_of_nonneg_left (norm_rhoTot_le_sum_norm_rhoAB a N M j b (mem_Ioi.mp hE))
          (Real.exp_pos _).le
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun eL _ => Finset.mul_sum _ _ _

/-- Summability over `J : ℤ` of the exponentially weighted `rhoTot` row integrals for any `α > 0`. -/
theorem summable_integral_exp_mul_norm_rhoTot (a : ℝ) (N M j : ℕ) (b : ℂ) {α : ℝ} (hα : 0 < α) :
    Summable fun J : ℤ =>
      ∫ E in Ioi |(J : ℝ)|, Real.exp (-α * E) * ‖rhoTot a N M j b E J‖ := by
  have hsum : Summable fun J : ℤ =>
      ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        ∫ E in Ioi |(J : ℝ)|, Real.exp (-α * E) *
          ‖rhoAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR) E J‖ :=
    summable_sum fun eL _ => summable_sum fun eR _ =>
      summable_integral_exp_mul_norm_rhoAB _ _ (Nat.cast_nonneg M) hα _
  refine hsum.of_nonneg_of_le
    (fun J => setIntegral_nonneg measurableSet_Ioi fun E _ => by positivity) fun J => ?_
  have hAB : ∀ eL eR : ℕ, IntegrableOn
      (fun E : ℝ => Real.exp (-α * E) *
        ‖rhoAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR) E J‖)
      (Ioi |(J : ℝ)|) := by
    intro eL eR
    obtain ⟨ρA, hρA⟩ : ∃ w : ℂ, w ^ 2 = h8ParamL a N j b eL :=
      ⟨_ ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow _ 2⟩
    obtain ⟨ρB, hρB⟩ : ∃ w : ℂ, w ^ 2 = h8ParamR a N b eR :=
      ⟨_ ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow _ 2⟩
    exact (integrableOn_and_integral_exp_mul_norm_rhoAB_le hρA hρB (Nat.cast_nonneg M) hα _ J).1
  have hdom : IntegrableOn
      (fun E : ℝ => ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        Real.exp (-α * E) *
          ‖rhoAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR) E J‖)
      (Ioi |(J : ℝ)|) :=
    integrableOn_finset_sum fun eL _ => integrableOn_finset_sum fun eR _ => hAB eL eR
  calc ∫ E in Ioi |(J : ℝ)|, Real.exp (-α * E) * ‖rhoTot a N M j b E J‖
      ≤ ∫ E in Ioi |(J : ℝ)|, ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
          Real.exp (-α * E) *
            ‖rhoAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR) E J‖ := by
        refine setIntegral_mono_on (integrableOn_exp_mul_norm_rhoTot a N M j b hα J) hdom
          measurableSet_Ioi fun E hE => ?_
        calc Real.exp (-α * E) * ‖rhoTot a N M j b E J‖
            ≤ Real.exp (-α * E) * ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
                ‖rhoAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR) E J‖ :=
              mul_le_mul_of_nonneg_left (norm_rhoTot_le_sum_norm_rhoAB a N M j b (mem_Ioi.mp hE))
                (Real.exp_pos _).le
          _ = _ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun eL _ => Finset.mul_sum _ _ _
    _ = ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
          ∫ E in Ioi |(J : ℝ)|, Real.exp (-α * E) *
            ‖rhoAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR) E J‖ := by
        rw [setIntegral_finset_sum (fun eL _ => integrableOn_finset_sum fun eR _ => hAB eL eR)]
        refine Finset.sum_congr rfl fun eL _ => setIntegral_finset_sum fun eR _ => hAB eL eR

/-- **Complex-temperature joint-Laplace crossing for `rhoTot` (`isl:F1`(3)):**
for arbitrary `b : ℂ`, `a : ℝ`, `N, M, j : ℕ`, and `β_L, β_R : ℂ` with `Re β_L, Re β_R > 0`. -/
theorem spinZ_h8_thermal_crossing (a : ℝ) (N M j : ℕ) (b : ℂ) {βL βR : ℂ}
    (hL : 0 < βL.re) (hR : 0 < βR.re) :
    ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
        spinThermalXC βL βR (((E + (J : ℝ)) / 2 : ℝ) : ℂ) (((E - (J : ℝ)) / 2 : ℝ) : ℂ) *
          rhoTot a N M j b E J =
      -(∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2, (-1 : ℂ) ^ (eL + eR) *
        (spinThermalXC βL βR (h8ParamL a N j b eL) (h8ParamR a N b eR) -
          spinThermalXC βL βR (h8ParamL a N j b eL + (M : ℝ)) (h8ParamR a N b eR + (M : ℝ)))) := by
  have hint : ∀ eL eR : ℕ, ∀ J : ℤ, IntegrableOn
      (fun E : ℝ => (-1 : ℂ) ^ (eL + eR) *
        (spinThermalXC βL βR (((E + (J : ℝ)) / 2 : ℝ) : ℂ) (((E - (J : ℝ)) / 2 : ℝ) : ℂ) *
          rhoAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR) E J))
      (Ioi |(J : ℝ)|) :=
    fun eL eR J => (integrableOn_spinThermalXC_rhoAB _ _ (Nat.cast_nonneg M) _ J hL hR).const_mul _
  have hsumJ : ∀ eL eR : ℕ, Summable fun J : ℤ =>
      (-1 : ℂ) ^ (eL + eR) *
        ∫ E in Ioi |(J : ℝ)|,
          spinThermalXC βL βR (((E + (J : ℝ)) / 2 : ℝ) : ℂ) (((E - (J : ℝ)) / 2 : ℝ) : ℂ) *
            rhoAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR) E J :=
    fun eL eR =>
      ((summable_norm_integral_spinThermalXC_rhoAB _ _ (Nat.cast_nonneg M) _ hL hR).of_norm).mul_left _
  have hrow : ∀ J : ℤ,
      (∫ E in Ioi |(J : ℝ)|,
        spinThermalXC βL βR (((E + (J : ℝ)) / 2 : ℝ) : ℂ) (((E - (J : ℝ)) / 2 : ℝ) : ℂ) *
          rhoTot a N M j b E J) =
      ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
        (-1 : ℂ) ^ (eL + eR) *
          ∫ E in Ioi |(J : ℝ)|,
            spinThermalXC βL βR (((E + (J : ℝ)) / 2 : ℝ) : ℂ) (((E - (J : ℝ)) / 2 : ℝ) : ℂ) *
              rhoAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR) E J := by
    intro J
    have h1 :
        (∫ E in Ioi |(J : ℝ)|,
          spinThermalXC βL βR (((E + (J : ℝ)) / 2 : ℝ) : ℂ) (((E - (J : ℝ)) / 2 : ℝ) : ℂ) *
            rhoTot a N M j b E J) =
        ∫ E in Ioi |(J : ℝ)|, ∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
          (-1 : ℂ) ^ (eL + eR) *
            (spinThermalXC βL βR (((E + (J : ℝ)) / 2 : ℝ) : ℂ) (((E - (J : ℝ)) / 2 : ℝ) : ℂ) *
              rhoAB (h8ParamL a N j b eL) (h8ParamR a N b eR) (M : ℝ) (h8Spin N j eL eR) E J) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun E hE => ?_
      rw [rhoTot_eq_sum_rhoAB a N M j b (mem_Ioi.mp hE), Finset.mul_sum]
      refine Finset.sum_congr rfl fun eL _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun eR _ => by ring
    rw [h1, setIntegral_finset_sum (fun eL _ => integrableOn_finset_sum fun eR _ => hint eL eR J)]
    refine Finset.sum_congr rfl fun eL _ => ?_
    rw [setIntegral_finset_sum (fun eR _ => hint eL eR J)]
    refine Finset.sum_congr rfl fun eR _ => integral_const_mul _ _
  simp_rw [hrow]
  rw [Summable.tsum_finsetSum (fun eL _ => summable_sum fun eR _ => hsumJ eL eR)]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun eL _ => ?_
  rw [Summable.tsum_finsetSum (fun eR _ => hsumJ eL eR), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun eR _ => ?_
  rw [tsum_mul_left,
    elementary_poincare_crossing (h8ParamL_sub_h8ParamR a N j b eL eR) (Nat.cast_nonneg M) hL hR]
  ring

/-- Four-term signed sum equals `h8ShiftOp N M f tL tR`. -/
lemma sum_four_sub_eq_h8ShiftOp (N M : ℕ) (f : ℝ × ℝ → ℝ) (tL tR : ℝ) :
    (∑ eL ∈ Finset.range 2, ∑ eR ∈ Finset.range 2,
      (-1 : ℝ) ^ (eL + eR) *
        (f (tL + (N : ℝ) * (eL : ℝ), tR + (N : ℝ) * (eR : ℝ)) -
          f (tL + (N : ℝ) * (eL : ℝ) + (M : ℝ), tR + (N : ℝ) * (eR : ℝ) + (M : ℝ)))) =
      h8ShiftOp N M f tL tR := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    mul_zero, mul_one, add_zero, zero_add, h8ShiftOp]
  have hL : tL + (N : ℝ) + (M : ℝ) = tL + (M : ℝ) + (N : ℝ) := by ring
  have hR : tR + (N : ℝ) + (M : ℝ) = tR + (M : ℝ) + (N : ℝ) := by ring
  rw [hL, hR]
  ring

/-- **Real-`b`, real-temperature thermal crossing for `rhoTot` (`isl:F1`(3)):**
for real `b : ℝ` and real `β_L, β_R > 0`, pairing `spinThermalX β_L β_R` against `rhoTot` gives
`-h8ShiftOp N M (spinThermalX β_L β_R) (2ab² + j) (2ab²)`. -/
theorem spinZ_h8_thermal_crossing_real (a : ℝ) (N M j : ℕ) (b : ℝ) {βL βR : ℝ}
    (hL : 0 < βL) (hR : 0 < βR) :
    ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
        ((Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j (b : ℂ) E J =
      -((h8ShiftOp N M (fun p => Spin.spinThermalX βL βR p.1 p.2)
          (2 * a * b ^ 2 + (j : ℝ)) (2 * a * b ^ 2) : ℝ) : ℂ) := by
  have h := spinZ_h8_thermal_crossing a N M j (b : ℂ)
    (βL := (βL : ℂ)) (βR := (βR : ℂ)) (by simpa using hL) (by simpa using hR)
  have hlhs :
      (∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
        ((Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j (b : ℂ) E J) =
      ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
        spinThermalXC (βL : ℂ) (βR : ℂ) (((E + (J : ℝ)) / 2 : ℝ) : ℂ) (((E - (J : ℝ)) / 2 : ℝ) : ℂ) *
          rhoTot a N M j (b : ℂ) E J := by
    refine tsum_congr fun J => setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
    rw [spinThermalXC_ofReal hL hR]
  rw [hlhs, h]
  congr 1
  rw [← sum_four_sub_eq_h8ShiftOp N M (fun p => Spin.spinThermalX βL βR p.1 p.2)
    (2 * a * b ^ 2 + (j : ℝ)) (2 * a * b ^ 2)]
  push_cast
  refine Finset.sum_congr rfl fun eL _ => Finset.sum_congr rfl fun eR _ => ?_
  have hPL : h8ParamL a N j (b : ℂ) eL =
      ((2 * a * b ^ 2 + (j : ℝ) + (N : ℝ) * (eL : ℝ) : ℝ) : ℂ) := by
    unfold h8ParamL; push_cast; ring
  have hPR : h8ParamR a N (b : ℂ) eR =
      ((2 * a * b ^ 2 + (N : ℝ) * (eR : ℝ) : ℝ) : ℂ) := by
    unfold h8ParamR; push_cast; ring
  have hPLM : h8ParamL a N j (b : ℂ) eL + (M : ℂ) =
      ((2 * a * b ^ 2 + (j : ℝ) + (N : ℝ) * (eL : ℝ) + (M : ℝ) : ℝ) : ℂ) := by
    rw [hPL]; push_cast; ring
  have hPRM : h8ParamR a N (b : ℂ) eR + (M : ℂ) =
      ((2 * a * b ^ 2 + (N : ℝ) * (eR : ℝ) + (M : ℝ) : ℝ) : ℂ) := by
    rw [hPR]; push_cast; ring
  rw [hPLM, hPRM, hPL, hPR, spinThermalXC_ofReal hL hR, spinThermalXC_ofReal hL hR]

/-! ## Section 3: Spectral pairing `h8Spec` and `eq:L3` on `\mathcal L_{\rm odd}` at real `b` -/

/-- Spectral side of the eight-term Poincare pairing `eq:L3`:
`h8Spec a Φ N M j b = -∑_{J ∈ ℤ} ∫_{|J|}^∞ Φ(√(E+J), √(E-J)) ρ^{(8,N,M)}_{b,j}(E, J) dE`,
evaluated in spectral `(t_L, t_R)` coordinates via `spinEvalT`. -/
noncomputable def h8Spec (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N M j : ℕ) (b : ℂ) : ℂ :=
  -(∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
    ((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
      rhoTot a N M j b E J)

/-- Complex-valued 2D power-series uniqueness, deduced componentwise from `spin_double_coeff_zero`. -/
lemma spin_double_coeff_zero_complex {c : ℕ × ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hzero : ∀ x y : ℝ, |x| < r → |y| < r →
      HasSum (fun p : ℕ × ℕ => c p * (((x ^ p.1 * y ^ p.2 : ℝ) : ℂ))) 0) :
    ∀ m n : ℕ, c (m, n) = 0 := by
  have hre : ∀ x y : ℝ, |x| < r → |y| < r →
      HasSum (fun p : ℕ × ℕ => (c p).re * (x ^ p.1 * y ^ p.2)) 0 := by
    intro x y hx hy
    have h := Complex.reCLM.hasSum (hzero x y hx hy)
    simpa only [Complex.reCLM_apply, Complex.zero_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] using h
  have him : ∀ x y : ℝ, |x| < r → |y| < r →
      HasSum (fun p : ℕ × ℕ => (c p).im * (x ^ p.1 * y ^ p.2)) 0 := by
    intro x y hx hy
    have h := Complex.imCLM.hasSum (hzero x y hx hy)
    simpa only [Complex.imCLM_apply, Complex.zero_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add] using h
  have h0re := spin_double_coeff_zero hr (fun x y hx hy => (hre x y hx hy).summable) hre
  have h0im := spin_double_coeff_zero hr (fun x y hx hy => (him x y hx hy).summable) him
  intro m n
  exact Complex.ext (h0re m n) (h0im m n)

/-- Row integrability and `J`-summability for a single Laguerre product `lagPsi (1/2) m t_L * lagPsi (1/2) n t_R`
paired with `rhoTot` at arbitrary complex `b : ℂ`. -/
lemma integrable_and_summable_lagPsi_rhoTot (a : ℝ) (N M j : ℕ) (b : ℂ) (m n : ℕ) :
    (∀ J : ℤ, IntegrableOn
      (fun E : ℝ =>
        ((lagPsi (1 / 2) m ((E + (J : ℝ)) / 2) * lagPsi (1 / 2) n ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j b E J)
      (Ioi |(J : ℝ)|)) ∧
    Summable fun J : ℤ =>
      ∫ E in Ioi |(J : ℝ)|,
        ‖((lagPsi (1 / 2) m ((E + (J : ℝ)) / 2) * lagPsi (1 / 2) n ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j b E J‖ := by
  set θ : ℝ := 1 / 2
  have hθ0 : 0 < θ := by norm_num [θ]
  have hθ1 : θ < 1 := by norm_num [θ]
  have hsθ : 0 < sTheta θ := sTheta_pos hθ0 hθ1
  set C : ℝ := (1 - θ)⁻¹ * θ⁻¹ ^ m * θ⁻¹ ^ n
  have hC0 : 0 ≤ C := by positivity
  have hpt : ∀ (J : ℤ) {E : ℝ}, |(J : ℝ)| < E →
      ‖((lagPsi (1 / 2) m ((E + (J : ℝ)) / 2) * lagPsi (1 / 2) n ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j b E J‖ ≤
        C * (Real.exp (-(2 * π * sTheta θ) * E) * ‖rhoTot a N M j b E J‖) := by
    intro J E hE
    have htL : 0 ≤ (E + (J : ℝ)) / 2 := by linarith [(abs_lt.mp hE).1]
    have htR : 0 ≤ (E - (J : ℝ)) / 2 := by linarith [(abs_lt.mp hE).2]
    have hm := abs_lagPsi_le (w := 1 / 2) (by norm_num) hθ0 hθ1 htL m
    have hn := abs_lagPsi_le (w := 1 / 2) (by norm_num) hθ0 hθ1 htR n
    have hrpow : (1 - θ) ^ (-(1 / 2 : ℝ)) * (1 - θ) ^ (-(1 / 2 : ℝ)) = (1 - θ)⁻¹ := by
      rw [← Real.rpow_add (by linarith : 0 < 1 - θ)]; norm_num
    have hexp : Real.exp (-2 * π * ((1 - θ) / (1 + θ)) * ((E + (J : ℝ)) / 2)) *
        Real.exp (-2 * π * ((1 - θ) / (1 + θ)) * ((E - (J : ℝ)) / 2)) =
        Real.exp (-(2 * π * sTheta θ) * E) := by
      rw [← Real.exp_add]; congr 1; unfold sTheta; ring
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hprod : |lagPsi (1 / 2) m ((E + (J : ℝ)) / 2)| * |lagPsi (1 / 2) n ((E - (J : ℝ)) / 2)| ≤
        C * Real.exp (-(2 * π * sTheta θ) * E) := by
      calc |lagPsi (1 / 2) m ((E + (J : ℝ)) / 2)| * |lagPsi (1 / 2) n ((E - (J : ℝ)) / 2)|
          ≤ ((1 - θ) ^ (-(1 / 2 : ℝ)) * θ⁻¹ ^ m * Real.exp (-2 * π * ((1 - θ) / (1 + θ)) * ((E + (J : ℝ)) / 2))) *
            ((1 - θ) ^ (-(1 / 2 : ℝ)) * θ⁻¹ ^ n * Real.exp (-2 * π * ((1 - θ) / (1 + θ)) * ((E - (J : ℝ)) / 2))) :=
            mul_le_mul hm hn (abs_nonneg _) (by positivity)
        _ = ((1 - θ) ^ (-(1 / 2 : ℝ)) * (1 - θ) ^ (-(1 / 2 : ℝ))) * θ⁻¹ ^ m * θ⁻¹ ^ n *
              (Real.exp (-2 * π * ((1 - θ) / (1 + θ)) * ((E + (J : ℝ)) / 2)) *
                Real.exp (-2 * π * ((1 - θ) / (1 + θ)) * ((E - (J : ℝ)) / 2))) := by ring
        _ = C * Real.exp (-(2 * π * sTheta θ) * E) := by rw [hrpow, hexp]
    calc |lagPsi (1 / 2) m ((E + (J : ℝ)) / 2)| * |lagPsi (1 / 2) n ((E - (J : ℝ)) / 2)| *
          ‖rhoTot a N M j b E J‖
        ≤ (C * Real.exp (-(2 * π * sTheta θ) * E)) * ‖rhoTot a N M j b E J‖ :=
          mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
      _ = C * (Real.exp (-(2 * π * sTheta θ) * E) * ‖rhoTot a N M j b E J‖) := by ring
  have hint : ∀ J : ℤ, IntegrableOn
      (fun E : ℝ =>
        ((lagPsi (1 / 2) m ((E + (J : ℝ)) / 2) * lagPsi (1 / 2) n ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j b E J)
      (Ioi |(J : ℝ)|) := by
    intro J
    have hcont : Continuous fun E : ℝ =>
        ((lagPsi (1 / 2) m ((E + (J : ℝ)) / 2) * lagPsi (1 / 2) n ((E - (J : ℝ)) / 2) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        (((continuous_lagPsi (1 / 2) m).comp ((continuous_id.add continuous_const).div_const 2)).mul
          ((continuous_lagPsi (1 / 2) n).comp ((continuous_id.sub continuous_const).div_const 2)))
    refine ((integrableOn_exp_mul_norm_rhoTot a N M j b (by positivity : 0 < 2 * π * sTheta θ) J).const_mul C).mono'
      (hcont.aestronglyMeasurable.mul (aestronglyMeasurable_rhoTot a N M j b J)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
    exact hpt J (mem_Ioi.mp hE)
  refine ⟨hint, ?_⟩
  have hsum := (summable_integral_exp_mul_norm_rhoTot a N M j b
    (by positivity : 0 < 2 * π * sTheta θ)).mul_left C
  refine hsum.of_nonneg_of_le
    (fun J => setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _) fun J => ?_
  calc ∫ E in Ioi |(J : ℝ)|,
        ‖((lagPsi (1 / 2) m ((E + (J : ℝ)) / 2) * lagPsi (1 / 2) n ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j b E J‖
      ≤ ∫ E in Ioi |(J : ℝ)|, C * (Real.exp (-(2 * π * sTheta θ) * E) * ‖rhoTot a N M j b E J‖) :=
        setIntegral_mono_on (hint J).norm
          ((integrableOn_exp_mul_norm_rhoTot a N M j b (by positivity) J).const_mul C)
          measurableSet_Ioi fun E hE => hpt J (mem_Ioi.mp hE)
    _ = C * ∫ E in Ioi |(J : ℝ)|, Real.exp (-(2 * π * sTheta θ) * E) * ‖rhoTot a N M j b E J‖ :=
        integral_const_mul _ _

/-- **Real-`b` `eq:L3` for unsymmetrised odd Laguerre products (`isl:F1`(3)):**
for any `a : ℝ`, `N, M, j : ℕ`, real `b : ℝ`, and `m, n : ℕ` with `Odd (m + n)`,
`h8ShiftOp N M (ψ_m ⊗ ψ_n) (2ab² + j) (2ab²) = -∑_J ∫_{|J|}^∞ ψ_m(t_L) ψ_n(t_R) rhoTot(E, J) dE`. -/
theorem spinZ_eqL3_lagPsi_real (a : ℝ) (N M j : ℕ) (b : ℝ) {m n : ℕ} (hmn : Odd (m + n)) :
    ((h8ShiftOp N M (fun p => lagPsi (1 / 2) m p.1 * lagPsi (1 / 2) n p.2)
        (2 * a * b ^ 2 + (j : ℝ)) (2 * a * b ^ 2) : ℝ) : ℂ) =
      -(∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
        ((lagPsi (1 / 2) m ((E + (J : ℝ)) / 2) * lagPsi (1 / 2) n ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j (b : ℂ) E J) := by
  set θ : ℝ := 1 / 2
  have hθ0 : 0 < θ := by norm_num [θ]
  have hθ1 : θ < 1 := by norm_num [θ]
  have hsθ : 0 < sTheta θ := sTheta_pos hθ0 hθ1
  set tL0 : ℝ := 2 * a * b ^ 2 + (j : ℝ)
  set tR0 : ℝ := 2 * a * b ^ 2
  let c : ℕ × ℕ → ℂ := fun p =>
    if Odd (p.1 + p.2) then
      (∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
        ((lagPsi (1 / 2) p.1 ((E + (J : ℝ)) / 2) * lagPsi (1 / 2) p.2 ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j (b : ℂ) E J) +
      ((h8ShiftOp N M (fun q => lagPsi (1 / 2) p.1 q.1 * lagPsi (1 / 2) p.2 q.2) tL0 tR0 : ℝ) : ℂ)
    else 0
  have hzero : ∀ ϖL ϖR : ℝ, |ϖL| < θ → |ϖR| < θ →
      HasSum (fun p : ℕ × ℕ => c p * (((ϖL ^ p.1 * ϖR ^ p.2 : ℝ) : ℂ))) 0 := by
    intro ϖL ϖR hϖL hϖR
    set βL : ℝ := (1 + ϖL) / (1 - ϖL)
    set βR : ℝ := (1 + ϖR) / (1 - ϖR)
    have hϖL1 : |ϖL| < 1 := hϖL.trans hθ1
    have hϖR1 : |ϖR| < 1 := hϖR.trans hθ1
    have hβL_pos : 0 < βL := (sTheta_pos hθ0 hθ1).trans (sTheta_lt_beta hθ0 hθ1 hϖL).1
    have hβR_pos : 0 < βR := (sTheta_pos hθ0 hθ1).trans (sTheta_lt_beta hθ0 hθ1 hϖR).1
    set D : ℝ := 2 * (1 - ϖL) ^ (1 / 2 : ℝ) * (1 - ϖR) ^ (1 / 2 : ℝ)
    -- Seed side: linear combination of 8 pointwise `spin_tensor_cayley_hasSum` identities
    have hpt_has : ∀ u v : ℝ, HasSum (fun p : ℕ × ℕ =>
        if Odd (p.1 + p.2) then
          ((ϖL ^ p.1 * ϖR ^ p.2 : ℝ) : ℂ) * ((lagPsi (1 / 2) p.1 u * lagPsi (1 / 2) p.2 v : ℝ) : ℂ)
        else 0)
        (((Spin.spinThermalX βL βR u v / D : ℝ) : ℂ)) := by
      intro u v
      have h := Complex.ofRealCLM.hasSum
        (spin_tensor_cayley_hasSum hϖL1 hϖR1 (rfl : βL = _) (rfl : βR = _) u v)
      refine h.congr_fun fun p => ?_
      dsimp only [Complex.ofRealCLM_apply]
      split_ifs <;> push_cast <;> ring
    have hseed : HasSum (fun p : ℕ × ℕ =>
        if Odd (p.1 + p.2) then
          ((h8ShiftOp N M (fun q => lagPsi (1 / 2) p.1 q.1 * lagPsi (1 / 2) p.2 q.2) tL0 tR0 : ℝ) : ℂ) *
            ((ϖL ^ p.1 * ϖR ^ p.2 : ℝ) : ℂ)
        else 0)
        (((h8ShiftOp N M (fun q => Spin.spinThermalX βL βR q.1 q.2) tL0 tR0 : ℝ) : ℂ) / (D : ℂ)) := by
      have h1 := hpt_has tL0 tR0
      have h2 := hpt_has (tL0 + N) tR0
      have h3 := hpt_has tL0 (tR0 + N)
      have h4 := hpt_has (tL0 + N) (tR0 + N)
      have h5 := hpt_has (tL0 + M) (tR0 + M)
      have h6 := hpt_has (tL0 + M + N) (tR0 + M)
      have h7 := hpt_has (tL0 + M) (tR0 + M + N)
      have h8 := hpt_has (tL0 + M + N) (tR0 + M + N)
      have hcomb := (((h1.sub h2).sub h3).add h4).sub (((h5.sub h6).sub h7).add h8)
      convert hcomb using 1
      · ext p
        split_ifs
        · unfold h8ShiftOp; push_cast; ring
        · ring
      · unfold h8ShiftOp; push_cast; ring
    -- Spectral side: dominated Fubini over `(p, J, E)`
    set qL : ℝ := |ϖL| / θ
    set qR : ℝ := |ϖR| / θ
    have hqL1 : qL < 1 := (div_lt_one hθ0).mpr hϖL
    have hqR1 : qR < 1 := (div_lt_one hθ0).mpr hϖR
    let rowInt : ℤ → ℝ := fun J =>
      ∫ E in Ioi |(J : ℝ)|, Real.exp (-(2 * π * sTheta θ) * E) * ‖rhoTot a N M j (b : ℂ) E J‖
    have hrow_sum : Summable rowInt :=
      summable_integral_exp_mul_norm_rhoTot a N M j (b : ℂ) (by positivity)
    let F : (ℕ × ℕ) → ℤ → ℝ → ℂ := fun p J E =>
      if Odd (p.1 + p.2) then
        ((ϖL ^ p.1 * ϖR ^ p.2 * (lagPsi (1 / 2) p.1 ((E + (J : ℝ)) / 2) *
          lagPsi (1 / 2) p.2 ((E - (J : ℝ)) / 2)) : ℝ) : ℂ) * rhoTot a N M j (b : ℂ) E J
      else 0
    have hF_dom : ∀ (p : ℕ × ℕ) (J : ℤ) {E : ℝ}, |(J : ℝ)| < E →
        ‖F p J E‖ ≤ ((1 - θ)⁻¹ * (qL ^ p.1 * qR ^ p.2)) *
          (Real.exp (-(2 * π * sTheta θ) * E) * ‖rhoTot a N M j (b : ℂ) E J‖) := by
      intro p J E hE
      dsimp only [F]
      split_ifs
      · have htL : 0 ≤ (E + (J : ℝ)) / 2 := by linarith [(abs_lt.mp hE).1]
        have htR : 0 ≤ (E - (J : ℝ)) / 2 := by linarith [(abs_lt.mp hE).2]
        have hm := abs_lagPsi_le (w := 1 / 2) (by norm_num) hθ0 hθ1 htL p.1
        have hn := abs_lagPsi_le (w := 1 / 2) (by norm_num) hθ0 hθ1 htR p.2
        have hrpow : (1 - θ) ^ (-(1 / 2 : ℝ)) * (1 - θ) ^ (-(1 / 2 : ℝ)) = (1 - θ)⁻¹ := by
          rw [← Real.rpow_add (by linarith : 0 < 1 - θ)]; norm_num
        have hexp : Real.exp (-2 * π * ((1 - θ) / (1 + θ)) * ((E + (J : ℝ)) / 2)) *
            Real.exp (-2 * π * ((1 - θ) / (1 + θ)) * ((E - (J : ℝ)) / 2)) =
            Real.exp (-(2 * π * sTheta θ) * E) := by
          rw [← Real.exp_add]; congr 1; unfold sTheta; ring
        have hqL : |ϖL| ^ p.1 * θ⁻¹ ^ p.1 = qL ^ p.1 := by
          dsimp only [qL]; rw [div_eq_mul_inv, mul_pow]
        have hqR : |ϖR| ^ p.2 * θ⁻¹ ^ p.2 = qR ^ p.2 := by
          dsimp only [qR]; rw [div_eq_mul_inv, mul_pow]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
        calc |ϖL| ^ p.1 * |ϖR| ^ p.2 *
              (|lagPsi (1 / 2) p.1 ((E + (J : ℝ)) / 2)| * |lagPsi (1 / 2) p.2 ((E - (J : ℝ)) / 2)|) *
              ‖rhoTot a N M j (b : ℂ) E J‖
            ≤ |ϖL| ^ p.1 * |ϖR| ^ p.2 *
                (((1 - θ) ^ (-(1 / 2 : ℝ)) * θ⁻¹ ^ p.1 * Real.exp (-2 * π * ((1 - θ) / (1 + θ)) * ((E + (J : ℝ)) / 2))) *
                 ((1 - θ) ^ (-(1 / 2 : ℝ)) * θ⁻¹ ^ p.2 * Real.exp (-2 * π * ((1 - θ) / (1 + θ)) * ((E - (J : ℝ)) / 2)))) *
                ‖rhoTot a N M j (b : ℂ) E J‖ := by
              gcongr
          _ = ((1 - θ) ^ (-(1 / 2 : ℝ)) * (1 - θ) ^ (-(1 / 2 : ℝ))) *
                ((|ϖL| ^ p.1 * θ⁻¹ ^ p.1) * (|ϖR| ^ p.2 * θ⁻¹ ^ p.2)) *
                (Real.exp (-2 * π * ((1 - θ) / (1 + θ)) * ((E + (J : ℝ)) / 2)) *
                  Real.exp (-2 * π * ((1 - θ) / (1 + θ)) * ((E - (J : ℝ)) / 2))) *
                ‖rhoTot a N M j (b : ℂ) E J‖ := by ring
          _ = ((1 - θ)⁻¹ * (qL ^ p.1 * qR ^ p.2)) *
                (Real.exp (-(2 * π * sTheta θ) * E) * ‖rhoTot a N M j (b : ℂ) E J‖) := by
              rw [hrpow, hqL, hqR, hexp]; ring
      · rw [norm_zero]
        have h1θ : 0 < 1 - θ := by linarith
        positivity
    have hF_int : ∀ (p : ℕ × ℕ) (J : ℤ), IntegrableOn (F p J) (Ioi |(J : ℝ)|) := by
      intro p J
      dsimp only [F]
      split_ifs
      · have hbase := (integrable_and_summable_lagPsi_rhoTot a N M j (b : ℂ) p.1 p.2).1 J
        exact IntegrableOn.congr_fun (hbase.const_mul ((ϖL ^ p.1 * ϖR ^ p.2 : ℝ) : ℂ))
          (fun E _ => by push_cast; ring) measurableSet_Ioi
      · exact integrableOn_zero
    have hF_norm_le : ∀ (p : ℕ × ℕ) (J : ℤ),
        ∫ E in Ioi |(J : ℝ)|, ‖F p J E‖ ≤ ((1 - θ)⁻¹ * (qL ^ p.1 * qR ^ p.2)) * rowInt J := by
      intro p J
      calc ∫ E in Ioi |(J : ℝ)|, ‖F p J E‖
          ≤ ∫ E in Ioi |(J : ℝ)|, ((1 - θ)⁻¹ * (qL ^ p.1 * qR ^ p.2)) *
              (Real.exp (-(2 * π * sTheta θ) * E) * ‖rhoTot a N M j (b : ℂ) E J‖) :=
            setIntegral_mono_on (hF_int p J).norm
              ((integrableOn_exp_mul_norm_rhoTot a N M j (b : ℂ) (by positivity) J).const_mul _)
              measurableSet_Ioi fun E hE => hF_dom p J (mem_Ioi.mp hE)
        _ = ((1 - θ)⁻¹ * (qL ^ p.1 * qR ^ p.2)) * rowInt J := integral_const_mul _ _
    have hgeom : Summable fun p : ℕ × ℕ => (1 - θ)⁻¹ * (qL ^ p.1 * qR ^ p.2) :=
      ((summable_geometric_of_lt_one (by positivity) hqL1).mul_of_nonneg
        (summable_geometric_of_lt_one (by positivity) hqR1)
        (fun _ => by positivity) (fun _ => by positivity)).mul_left _
    have hF_sum_J : ∀ J : ℤ, Summable fun p : ℕ × ℕ => ∫ E in Ioi |(J : ℝ)|, ‖F p J E‖ := fun J =>
      (hgeom.mul_right (rowInt J)).of_nonneg_of_le
        (fun _ => setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _)
        (fun p => hF_norm_le p J)
    have hrow_has : ∀ J : ℤ, HasSum (fun p : ℕ × ℕ => ∫ E in Ioi |(J : ℝ)|, F p J E)
        ((∫ E in Ioi |(J : ℝ)|,
          ((Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
            rhoTot a N M j (b : ℂ) E J) / (D : ℂ)) := by
      intro J
      have hhas := hasSum_integral_of_summable_integral_norm (fun p => hF_int p J) (hF_sum_J J)
      have hpt : ∀ E : ℝ, (∑' p : ℕ × ℕ, F p J E) =
          (((Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
            rhoTot a N M j (b : ℂ) E J) / (D : ℂ) := by
        intro E
        have h1 := ((hpt_has ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2)).mul_right
          (rhoTot a N M j (b : ℂ) E J)).tsum_eq
        have hdiv : ((Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) / D : ℝ) : ℂ) *
              rhoTot a N M j (b : ℂ) E J =
            ((Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
              rhoTot a N M j (b : ℂ) E J / (D : ℂ) := by
          rw [Complex.ofReal_div, div_mul_eq_mul_div]
        rw [← hdiv, ← h1]
        refine tsum_congr fun p => ?_
        dsimp only [F]
        split_ifs <;> push_cast <;> ring
      simp_rw [hpt] at hhas
      rwa [integral_div] at hhas
    have hprod_sum : Summable fun q : (ℕ × ℕ) × ℤ => ∫ E in Ioi |(q.2 : ℝ)|, F q.1 q.2 E := by
      have hdom_prod : Summable fun q : (ℕ × ℕ) × ℤ =>
          ((1 - θ)⁻¹ * (qL ^ q.1.1 * qR ^ q.1.2)) * rowInt q.2 :=
        hgeom.mul_of_nonneg hrow_sum (fun p => by
          have : 0 < 1 - θ := by linarith
          show 0 ≤ (1 - θ)⁻¹ * (qL ^ p.1 * qR ^ p.2)
          positivity)
          (fun _ => setIntegral_nonneg measurableSet_Ioi fun _ _ => by positivity)
      refine Summable.of_norm (hdom_prod.of_nonneg_of_le (fun _ => norm_nonneg _) fun q => ?_)
      exact (norm_integral_le_integral_norm _).trans (hF_norm_le q.1 q.2)
    have hspec : HasSum (fun p : ℕ × ℕ => ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|, F p J E)
        ((∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
          ((Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
            rhoTot a N M j (b : ℂ) E J) / (D : ℂ)) := by
      have hswap : HasSum (fun p : ℕ × ℕ => ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|, F p J E)
          (∑' J : ℤ, ∑' p : ℕ × ℕ, ∫ E in Ioi |(J : ℝ)|, F p J E) := by
        have h1 : HasSum (fun p : ℕ × ℕ => ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|, F p J E)
            (∑' q : (ℕ × ℕ) × ℤ, ∫ E in Ioi |(q.2 : ℝ)|, F q.1 q.2 E) :=
          hprod_sum.hasSum.prod_fiberwise fun p =>
            (hprod_sum.comp_injective (Prod.mk_right_injective p)).hasSum
        have h2 : ∑' q : (ℕ × ℕ) × ℤ, ∫ E in Ioi |(q.2 : ℝ)|, F q.1 q.2 E =
            ∑' J : ℤ, ∑' p : ℕ × ℕ, ∫ E in Ioi |(J : ℝ)|, F p J E := by
          have h3 := (Equiv.prodComm ℤ (ℕ × ℕ)).hasSum_iff.mpr hprod_sum.hasSum
          have h4 := h3.prod_fiberwise fun J =>
            ((Equiv.prodComm ℤ (ℕ × ℕ)).summable_iff.mpr hprod_sum |>.comp_injective
              (Prod.mk_right_injective J)).hasSum
          exact h4.tsum_eq.symm
        rwa [← h2]
      have hval : (∑' J : ℤ, ∑' p : ℕ × ℕ, ∫ E in Ioi |(J : ℝ)|, F p J E) =
          (∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
            ((Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
              rhoTot a N M j (b : ℂ) E J) / (D : ℂ) := by
        rw [← tsum_div_const]
        exact tsum_congr fun J => (hrow_has J).tsum_eq
      rwa [hval] at hswap
    have hsum_zero := hspec.add hseed
    rw [spinZ_h8_thermal_crossing_real a N M j b hβL_pos hβR_pos, neg_div, neg_add_cancel] at hsum_zero
    refine hsum_zero.congr_fun fun p => ?_
    dsimp only [c, F]
    split_ifs
    · have hpull : (∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
          ((ϖL ^ p.1 * ϖR ^ p.2 * (lagPsi (1 / 2) p.1 ((E + (J : ℝ)) / 2) *
            lagPsi (1 / 2) p.2 ((E - (J : ℝ)) / 2)) : ℝ) : ℂ) * rhoTot a N M j (b : ℂ) E J) =
        ((ϖL ^ p.1 * ϖR ^ p.2 : ℝ) : ℂ) *
          ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
            ((lagPsi (1 / 2) p.1 ((E + (J : ℝ)) / 2) * lagPsi (1 / 2) p.2 ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
              rhoTot a N M j (b : ℂ) E J := by
        rw [← tsum_mul_left]
        refine tsum_congr fun J => ?_
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
        push_cast; ring
      rw [hpull]; ring
    · simp
  have h0 := spin_double_coeff_zero_complex hθ0 hzero m n
  dsimp only [c] at h0
  simp only [hmn, ↓reduceIte] at h0
  exact eq_neg_of_add_eq_zero_right h0

/-- Evaluation of `spinOddLaguerreBasis m n` in spectral coordinates `(t_L, t_R)` on `t_L, t_R ≥ 0`. -/
lemma spinEvalT_oddLagBasis {tL tR : ℝ} (htL : 0 ≤ tL) (htR : 0 ≤ tR) (m n : ℕ) :
    spinEvalT (spinOddLaguerreBasis m n) (tL, tR) =
      (1 / 2 : ℝ) * (lagPsi (1 / 2) m tL * lagPsi (1 / 2) n tR +
        lagPsi (1 / 2) n tL * lagPsi (1 / 2) m tR) := by
  unfold spinEvalT spinOddLaguerreBasis
  have h1 : Real.sqrt (2 * tL) ^ 2 / 2 = tL := by rw [Real.sq_sqrt (by linarith)]; ring
  have h2 : Real.sqrt (2 * tR) ^ 2 / 2 = tR := by rw [Real.sq_sqrt (by linarith)]; ring
  rw [h1, h2]
  ring

/-- Row integrability and `J`-summability for a swap-symmetrised basis function
`spinOddLaguerreBasis m n` paired with `rhoTot` at arbitrary complex `b : ℂ`. -/
lemma integrable_and_summable_oddLagBasis_rhoTot (a : ℝ) (N M j : ℕ) (b : ℂ) (m n : ℕ) :
    (∀ J : ℤ, IntegrableOn
      (fun E : ℝ =>
        ((spinEvalT (spinOddLaguerreBasis m n) ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j b E J)
      (Ioi |(J : ℝ)|)) ∧
    Summable fun J : ℤ =>
      ∫ E in Ioi |(J : ℝ)|,
        ‖((spinEvalT (spinOddLaguerreBasis m n) ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j b E J‖ := by
  obtain ⟨hi1, hs1⟩ := integrable_and_summable_lagPsi_rhoTot a N M j b m n
  obtain ⟨hi2, hs2⟩ := integrable_and_summable_lagPsi_rhoTot a N M j b n m
  have hpt : ∀ (J : ℤ) {E : ℝ}, |(J : ℝ)| < E →
      ((spinEvalT (spinOddLaguerreBasis m n) ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j b E J =
        (1 / 2 : ℂ) *
          (((lagPsi (1 / 2) m ((E + (J : ℝ)) / 2) * lagPsi (1 / 2) n ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
              rhoTot a N M j b E J +
            ((lagPsi (1 / 2) n ((E + (J : ℝ)) / 2) * lagPsi (1 / 2) m ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
              rhoTot a N M j b E J) := by
    intro J E hE
    rw [spinEvalT_oddLagBasis (by linarith [(abs_lt.mp hE).1]) (by linarith [(abs_lt.mp hE).2])]
    push_cast; ring
  have hint : ∀ J : ℤ, IntegrableOn
      (fun E : ℝ =>
        ((spinEvalT (spinOddLaguerreBasis m n) ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j b E J)
      (Ioi |(J : ℝ)|) := by
    intro J
    exact IntegrableOn.congr_fun (((hi1 J).add (hi2 J)).const_mul (1 / 2 : ℂ))
      (fun E hE => (hpt J (mem_Ioi.mp hE)).symm) measurableSet_Ioi
  refine ⟨hint, ?_⟩
  refine ((hs1.add hs2).mul_left (1 / 2 : ℝ)).of_nonneg_of_le
    (fun J => setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _) fun J => ?_
  calc ∫ E in Ioi |(J : ℝ)|,
        ‖((spinEvalT (spinOddLaguerreBasis m n) ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j b E J‖
      ≤ ∫ E in Ioi |(J : ℝ)|, (1 / 2 : ℝ) *
          (‖((lagPsi (1 / 2) m ((E + (J : ℝ)) / 2) * lagPsi (1 / 2) n ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
              rhoTot a N M j b E J‖ +
           ‖((lagPsi (1 / 2) n ((E + (J : ℝ)) / 2) * lagPsi (1 / 2) m ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
              rhoTot a N M j b E J‖) := by
        refine setIntegral_mono_on (hint J).norm (((hi1 J).norm.add (hi2 J).norm).const_mul _)
          measurableSet_Ioi fun E hE => ?_
        rw [hpt J (mem_Ioi.mp hE), norm_mul,
          show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = (1 / 2 : ℝ) * ((∫ E in Ioi |(J : ℝ)|,
          ‖((lagPsi (1 / 2) m ((E + (J : ℝ)) / 2) * lagPsi (1 / 2) n ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
            rhoTot a N M j b E J‖) +
          (∫ E in Ioi |(J : ℝ)|,
            ‖((lagPsi (1 / 2) n ((E + (J : ℝ)) / 2) * lagPsi (1 / 2) m ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
              rhoTot a N M j b E J‖)) := by
        rw [integral_const_mul, integral_add (hi1 J).norm (hi2 J).norm]

/-- **Real-`b` `eq:L3` on a swap-symmetrised odd Laguerre basis function (`isl:F1`(3)):**
for `a ≥ 0`, `N, M, j : ℕ`, real `b : ℝ`, and `Odd (m + n)`,
`h8Shift a (spinOddLaguerreBasis m n) N M j b = h8Spec a (spinOddLaguerreBasis m n) N M j (b : ℂ)`. -/
theorem spinZ_eqL3_oddLagBasis_real {a : ℝ} (ha : 0 ≤ a) (N M j : ℕ) (b : ℝ) {m n : ℕ}
    (hmn : Odd (m + n)) :
    ((h8Shift a (spinOddLaguerreBasis m n) N M j b : ℝ) : ℂ) =
      h8Spec a (spinOddLaguerreBasis m n) N M j (b : ℂ) := by
  have hnm : Odd (n + m) := by rwa [add_comm]
  have h1 := spinZ_eqL3_lagPsi_real a N M j b hmn
  have h2 := spinZ_eqL3_lagPsi_real a N M j b hnm
  obtain ⟨hi1, hs1⟩ := integrable_and_summable_lagPsi_rhoTot a N M j (b : ℂ) m n
  obtain ⟨hi2, hs2⟩ := integrable_and_summable_lagPsi_rhoTot a N M j (b : ℂ) n m
  have hhs1 : Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|,
      ((lagPsi (1 / 2) m ((E + (J : ℝ)) / 2) * lagPsi (1 / 2) n ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
        rhoTot a N M j (b : ℂ) E J :=
    Summable.of_norm (hs1.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun _ => norm_integral_le_integral_norm _))
  have hhs2 : Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|,
      ((lagPsi (1 / 2) n ((E + (J : ℝ)) / 2) * lagPsi (1 / 2) m ((E - (J : ℝ)) / 2) : ℝ) : ℂ) *
        rhoTot a N M j (b : ℂ) E J :=
    Summable.of_norm (hs2.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun _ => norm_integral_le_integral_norm _))
  have hshift_eq :
      h8Shift a (spinOddLaguerreBasis m n) N M j b =
        (1 / 2 : ℝ) *
          (h8ShiftOp N M (fun p => lagPsi (1 / 2) m p.1 * lagPsi (1 / 2) n p.2)
              (2 * a * b ^ 2 + (j : ℝ)) (2 * a * b ^ 2) +
            h8ShiftOp N M (fun p => lagPsi (1 / 2) n p.1 * lagPsi (1 / 2) m p.2)
              (2 * a * b ^ 2 + (j : ℝ)) (2 * a * b ^ 2)) := by
    unfold h8Shift h8ShiftOp
    have hnn : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
        spinEvalT (spinOddLaguerreBasis m n) (u, v) =
          (1 / 2 : ℝ) * (lagPsi (1 / 2) m u * lagPsi (1 / 2) n v +
            lagPsi (1 / 2) n u * lagPsi (1 / 2) m v) :=
      fun u v hu hv => spinEvalT_oddLagBasis hu hv m n
    have h0L : 0 ≤ 2 * a * b ^ 2 + (j : ℝ) := by positivity
    have h0R : 0 ≤ 2 * a * b ^ 2 := by positivity
    rw [hnn _ _ h0L h0R, hnn _ _ (by positivity) h0R, hnn _ _ h0L (by positivity),
      hnn _ _ (by positivity) (by positivity), hnn _ _ (by positivity) (by positivity),
      hnn _ _ (by positivity) (by positivity), hnn _ _ (by positivity) (by positivity),
      hnn _ _ (by positivity) (by positivity)]
    ring
  rw [hshift_eq]
  push_cast
  rw [h1, h2]
  unfold h8Spec
  rw [← neg_add, mul_neg, ← hhs1.tsum_add hhs2, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun J => ?_
  rw [← integral_add (hi1 J) (hi2 J), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun E hE => ?_
  rw [spinEvalT_oddLagBasis (by linarith [(abs_lt.mp (mem_Ioi.mp hE)).1])
    (by linarith [(abs_lt.mp (mem_Ioi.mp hE)).2])]
  push_cast; ring

/-- **Headline (P6b milestone 2, `isl:F1`(3), `eq:L3` on `\mathcal L_{\rm odd}` at real `b`):**
for every `a ≥ 0`, `Φ ∈ spinOddLagSpan`, `N, M, j : ℕ`, and real `b : ℝ`, the spectral integral
converges absolutely on every spin row and absolutely over `J ∈ ℤ`, and satisfies `eq:L3`:
`h8Shift a Φ N M j b = -∑_{J ∈ ℤ} ∫_{|J|}^∞ spinEvalT Φ ((E+J)/2, (E-J)/2) · rhoTot a N M j b E J dE`. -/
theorem spinZ_eqL3_oddLagSpan_real {a : ℝ} (ha : 0 ≤ a) {Φ : ℝ × ℝ → ℝ} (hΦ : Φ ∈ spinOddLagSpan)
    (N M j : ℕ) (b : ℝ) :
    (∀ J : ℤ, IntegrableOn
      (fun E : ℝ =>
        ((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j (b : ℂ) E J)
      (Ioi |(J : ℝ)|)) ∧
    (Summable fun J : ℤ =>
      ∫ E in Ioi |(J : ℝ)|,
        ‖((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j (b : ℂ) E J‖) ∧
    ((h8Shift a Φ N M j b : ℝ) : ℂ) = h8Spec a Φ N M j (b : ℂ) := by
  refine Submodule.span_induction
    (p := fun f _ =>
      (∀ J : ℤ, IntegrableOn
        (fun E : ℝ =>
          ((spinEvalT f ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
            rhoTot a N M j (b : ℂ) E J)
        (Ioi |(J : ℝ)|)) ∧
      (Summable fun J : ℤ =>
        ∫ E in Ioi |(J : ℝ)|,
          ‖((spinEvalT f ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
            rhoTot a N M j (b : ℂ) E J‖) ∧
      ((h8Shift a f N M j b : ℝ) : ℂ) = h8Spec a f N M j (b : ℂ))
    ?_ ?_ ?_ ?_ hΦ
  · rintro _ ⟨m, n, hmn, rfl⟩
    obtain ⟨hi, hs⟩ := integrable_and_summable_oddLagBasis_rhoTot a N M j (b : ℂ) m n
    exact ⟨hi, hs, spinZ_eqL3_oddLagBasis_real ha N M j b hmn⟩
  · refine ⟨fun J => ?_, ?_, ?_⟩
    · simp only [spinEvalT, Pi.zero_apply, Complex.ofReal_zero, zero_mul]
      exact integrableOn_zero
    · simp only [spinEvalT, Pi.zero_apply, Complex.ofReal_zero, zero_mul, norm_zero, integral_zero]
      exact summable_zero
    · simp [h8Shift, h8ShiftOp, h8Spec, spinEvalT]
  · rintro f g _ _ ⟨hfi, hfs, hfeq⟩ ⟨hgi, hgs, hgeq⟩
    have hpt : ∀ (J : ℤ) (E : ℝ),
        ((spinEvalT (f + g) ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
            rhoTot a N M j (b : ℂ) E J =
          ((spinEvalT f ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
            rhoTot a N M j (b : ℂ) E J +
          ((spinEvalT g ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
            rhoTot a N M j (b : ℂ) E J := by
      intro J E; unfold spinEvalT; simp only [Pi.add_apply]; push_cast; ring
    have hi : ∀ J : ℤ, IntegrableOn
        (fun E : ℝ =>
          ((spinEvalT (f + g) ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
            rhoTot a N M j (b : ℂ) E J)
        (Ioi |(J : ℝ)|) := fun J =>
      ((hfi J).add (hgi J)).congr_fun (fun E _ => (hpt J E).symm) measurableSet_Ioi
    have hs : Summable fun J : ℤ =>
        ∫ E in Ioi |(J : ℝ)|,
          ‖((spinEvalT (f + g) ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
            rhoTot a N M j (b : ℂ) E J‖ := by
      refine (hfs.add hgs).of_nonneg_of_le
        (fun J => setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _) fun J => ?_
      calc ∫ E in Ioi |(J : ℝ)|,
            ‖((spinEvalT (f + g) ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
              rhoTot a N M j (b : ℂ) E J‖
          ≤ ∫ E in Ioi |(J : ℝ)|,
              (‖((spinEvalT f ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
                  rhoTot a N M j (b : ℂ) E J‖ +
               ‖((spinEvalT g ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
                  rhoTot a N M j (b : ℂ) E J‖) :=
            setIntegral_mono_on (hi J).norm ((hfi J).norm.add (hgi J).norm) measurableSet_Ioi
              fun E _ => by rw [hpt J E]; exact norm_add_le _ _
        _ = (∫ E in Ioi |(J : ℝ)|,
              ‖((spinEvalT f ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
                rhoTot a N M j (b : ℂ) E J‖) +
            (∫ E in Ioi |(J : ℝ)|,
              ‖((spinEvalT g ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
                rhoTot a N M j (b : ℂ) E J‖) :=
            integral_add (hfi J).norm (hgi J).norm
    refine ⟨hi, hs, ?_⟩
    have hshift_add : h8Shift a (f + g) N M j b = h8Shift a f N M j b + h8Shift a g N M j b := by
      unfold h8Shift h8ShiftOp spinEvalT; simp only [Pi.add_apply]; ring
    have hf_sum : Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|,
        ((spinEvalT f ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j (b : ℂ) E J :=
      Summable.of_norm (hfs.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun _ => norm_integral_le_integral_norm _))
    have hg_sum : Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|,
        ((spinEvalT g ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N M j (b : ℂ) E J :=
      Summable.of_norm (hgs.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun _ => norm_integral_le_integral_norm _))
    rw [hshift_add, Complex.ofReal_add, hfeq, hgeq]
    unfold h8Spec
    rw [← neg_add, ← hf_sum.tsum_add hg_sum]
    congr 1
    refine tsum_congr fun J => ?_
    rw [← integral_add (hfi J) (hgi J)]
    exact setIntegral_congr_fun measurableSet_Ioi fun E _ => (hpt J E).symm
  · rintro r f _ ⟨hfi, hfs, hfeq⟩
    have hpt : ∀ (J : ℤ) (E : ℝ),
        ((spinEvalT (r • f) ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
            rhoTot a N M j (b : ℂ) E J =
          (r : ℂ) * (((spinEvalT f ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
            rhoTot a N M j (b : ℂ) E J) := by
      intro J E; unfold spinEvalT; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
    have hi : ∀ J : ℤ, IntegrableOn
        (fun E : ℝ =>
          ((spinEvalT (r • f) ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
            rhoTot a N M j (b : ℂ) E J)
        (Ioi |(J : ℝ)|) := fun J =>
      IntegrableOn.congr_fun ((hfi J).const_mul (r : ℂ)) (fun E _ => (hpt J E).symm) measurableSet_Ioi
    have hs : Summable fun J : ℤ =>
        ∫ E in Ioi |(J : ℝ)|,
          ‖((spinEvalT (r • f) ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
            rhoTot a N M j (b : ℂ) E J‖ := by
      refine (hfs.mul_left |r|).congr fun J => ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
      rw [hpt J E, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine ⟨hi, hs, ?_⟩
    have hshift_smul : h8Shift a (r • f) N M j b = r * h8Shift a f N M j b := by
      unfold h8Shift h8ShiftOp spinEvalT; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hshift_smul, Complex.ofReal_mul, hfeq]
    unfold h8Spec
    rw [mul_neg, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun J => ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun E _ => (hpt J E).symm

/-! ## Dependency checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.psi8_eq_chiral_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.psi8_eq_chiral_exp

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.poincareSum_psi8_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.poincareSum_psi8_smul

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.rhoC_eq_sum_rhoABTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.rhoC_eq_sum_rhoABTerm

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.rhoTot_eq_sum_rhoAB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.rhoTot_eq_sum_rhoAB

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.poincareSum_psi8_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.poincareSum_psi8_expansion

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_h8_thermal_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_h8_thermal_crossing

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_h8_thermal_crossing_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_h8_thermal_crossing_real

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL3_lagPsi_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL3_lagPsi_real

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL3_oddLagBasis_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL3_oddLagBasis_real

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL3_oddLagSpan_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL3_oddLagSpan_real

end FormalResearch.ModularBootstrap.Spin.SpinZ
