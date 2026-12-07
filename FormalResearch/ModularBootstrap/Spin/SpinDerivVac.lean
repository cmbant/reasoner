module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinDerivSpan

/-!
# Vacuum values of derivative functionals and threshold equality (`isl:finite`, Piece 4)

Proves Piece 4 for `isl:finite` (`spinning_integer_overview.tex`, Corollary ISL-F):
- Defines the derivative vacuum value
  `spinDerivVacBasis a k l = ∂_{β_L}^k ∂_{β_R}^l X_{β_L, β_R, vac}|_{β_L = β_R = 1}`
  directly from `spinThermalXVac`, and justifies termwise differentiation under the Cardy
  vacuum integral (`spinDerivVacBasis_eq_spinVacT`) via 1D termwise integration of the
  Laguerre generating series against `V_1(r) dr`.
- Defines finite-order derivative combinations (`spinDerivComb`, `spinDerivVacComb`),
  feasibility (`spinDerivFeasible`), and the optimal order-`P` derivative threshold
  (`spinDerivThr`), and proves exact equality `spinDerivThr a Ω F P = spinLagThrN a Ω F P`
  on every swap-invariant cone `Ω` and prescribed set `F` (`a ≥ 2`).
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set Finset
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.LP

/-! ### Piece 4: Vacuum values of derivative functionals and termwise differentiation -/

/-- Dual chiral vacuum factor `q̃_a(β) = β^{-1/2} q_a(β^{-1})`. -/
noncomputable def spinVacuumQTilde (a β : ℝ) : ℝ :=
  β ^ (-(1 / 2 : ℝ)) * spinVacuumQ a β⁻¹

/-- `(k, l)`-th derivative of the vacuum term `X_{β_L, β_R, vac}` at `β_L = β_R = 1`. -/
noncomputable def spinDerivVacBasis (a : ℝ) (k l : ℕ) : ℝ :=
  iteratedDeriv k (fun βL => iteratedDeriv l (fun βR => spinThermalXVac a βL βR) 1) 1

lemma contDiffAt_spinVacuumQ (a : ℝ) {β : ℝ} (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (spinVacuumQ a) β := by
  unfold spinVacuumQ
  exact (contDiffAt_const.mul contDiffAt_id).exp.mul
    (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id).exp)

lemma contDiffAt_spinVacuumQTilde (a : ℝ) {β : ℝ} (hβ : β ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (spinVacuumQTilde a) β := by
  unfold spinVacuumQTilde
  exact (contDiffAt_id.rpow_const_of_ne hβ).mul
    ((contDiffAt_spinVacuumQ a n).comp β (contDiffAt_id.inv hβ))

private lemma spinThermalXVac_eq_prod_sub (a : ℝ) {βL βR : ℝ} (hβL : 0 < βL) (hβR : 0 < βR) :
    spinThermalXVac a βL βR =
      spinVacuumQ a βL * spinVacuumQ a βR - spinVacuumQTilde a βL * spinVacuumQTilde a βR := by
  unfold spinThermalXVac spinVacuumV spinVacuumQTilde
  have hpow : (βL * βR) ^ (-(1 / 2 : ℝ)) = βL ^ (-(1 / 2 : ℝ)) * βR ^ (-(1 / 2 : ℝ)) :=
    Real.mul_rpow hβL.le hβR.le
  rw [hpow]
  ring

/-- Factorisation of nested derivatives of `spinThermalXVac` at `β_L = β_R = 1`. -/
theorem spinDerivVacBasis_eq_prod_sub (a : ℝ) (k l : ℕ) :
    spinDerivVacBasis a k l =
      iteratedDeriv k (spinVacuumQ a) 1 * iteratedDeriv l (spinVacuumQ a) 1 -
      iteratedDeriv k (spinVacuumQTilde a) 1 * iteratedDeriv l (spinVacuumQTilde a) 1 := by
  unfold spinDerivVacBasis
  have hinner : ∀ βL : ℝ, 0 < βL →
      iteratedDeriv l (fun βR => spinThermalXVac a βL βR) 1 =
        spinVacuumQ a βL * iteratedDeriv l (spinVacuumQ a) 1 -
        spinVacuumQTilde a βL * iteratedDeriv l (spinVacuumQTilde a) 1 := by
    intro βL hβL
    have heq : (fun βR => spinThermalXVac a βL βR) =ᶠ[𝓝 (1 : ℝ)]
        (fun βR => spinVacuumQ a βL * spinVacuumQ a βR -
          spinVacuumQTilde a βL * spinVacuumQTilde a βR) := by
      filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) ∈ Set.Ioi (0 : ℝ))] with βR hβR
      exact spinThermalXVac_eq_prod_sub a hβL hβR
    rw [heq.iteratedDeriv_eq l]
    have h1 : ContDiffAt ℝ l (fun βR => spinVacuumQ a βL * spinVacuumQ a βR) 1 :=
      contDiffAt_const.mul (contDiffAt_spinVacuumQ a l)
    have h2 : ContDiffAt ℝ l (fun βR => spinVacuumQTilde a βL * spinVacuumQTilde a βR) 1 :=
      contDiffAt_const.mul (contDiffAt_spinVacuumQTilde a one_ne_zero l)
    rw [show (fun βR => spinVacuumQ a βL * spinVacuumQ a βR -
          spinVacuumQTilde a βL * spinVacuumQTilde a βR) =
        (fun βR => spinVacuumQ a βL * spinVacuumQ a βR) -
        (fun βR => spinVacuumQTilde a βL * spinVacuumQTilde a βR) from rfl,
      iteratedDeriv_sub h1 h2, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  have houter : (fun βL => iteratedDeriv l (fun βR => spinThermalXVac a βL βR) 1) =ᶠ[𝓝 (1 : ℝ)]
      (fun βL => spinVacuumQ a βL * iteratedDeriv l (spinVacuumQ a) 1 -
        spinVacuumQTilde a βL * iteratedDeriv l (spinVacuumQTilde a) 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) ∈ Set.Ioi (0 : ℝ))] with βL hβL
    exact hinner βL hβL
  rw [houter.iteratedDeriv_eq k]
  have h1 : ContDiffAt ℝ k (fun βL => spinVacuumQ a βL * iteratedDeriv l (spinVacuumQ a) 1) 1 :=
    (contDiffAt_spinVacuumQ a k).mul contDiffAt_const
  have h2 : ContDiffAt ℝ k
      (fun βL => spinVacuumQTilde a βL * iteratedDeriv l (spinVacuumQTilde a) 1) 1 :=
    (contDiffAt_spinVacuumQTilde a one_ne_zero k).mul contDiffAt_const
  rw [show (fun βL => spinVacuumQ a βL * iteratedDeriv l (spinVacuumQ a) 1 -
        spinVacuumQTilde a βL * iteratedDeriv l (spinVacuumQTilde a) 1) =
      (fun βL => spinVacuumQ a βL * iteratedDeriv l (spinVacuumQ a) 1) -
      (fun βL => spinVacuumQTilde a βL * iteratedDeriv l (spinVacuumQTilde a) 1) from rfl,
    iteratedDeriv_sub h1 h2, iteratedDeriv_mul_const_field, iteratedDeriv_mul_const_field]

/-- 1D chiral Cardy integral `I_m(a) = ∫_ℝ ψ_m(r²/2) V_1(a, r) dr`. -/
noncomputable def spinLagCardyInt (a : ℝ) (m : ℕ) : ℝ :=
  ∫ r : ℝ, lagPsi (1 / 2) m (r ^ 2 / 2) * spinV1 a r

lemma integrable_lagPsi_spinV1 {a : ℝ} (ha : 2 ≤ a) (m : ℕ) :
    Integrable (fun r : ℝ => lagPsi (1 / 2) m (r ^ 2 / 2) * spinV1 a r) := by
  have hθ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hθ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hs0 : 0 < sTheta (1 / 2) := sTheta_pos hθ0 hθ1
  have hbase := (spin_gaussian_V1 ha hs0).1
  have hcont : Continuous (fun r : ℝ => lagPsi (1 / 2) m (r ^ 2 / 2) * spinV1 a r) := by
    have hV1 : Continuous (spinV1 a) := by unfold spinV1; fun_prop
    exact ((continuous_lagPsi (1 / 2) m).comp (by fun_prop)).mul hV1
  refine Integrable.mono' (hbase.const_mul ((1 - (1 / 2 : ℝ)) ^ (-(1 / 2 : ℝ)) * (1 / 2 : ℝ)⁻¹ ^ m))
    hcont.aestronglyMeasurable (Eventually.of_forall fun r => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (spinV1_nonneg ha r)]
  have hbd := abs_lagPsi_le (w := 1 / 2) (by norm_num) hθ0 hθ1
    (show 0 ≤ r ^ 2 / 2 by positivity) m
  have hexp : -2 * π * ((1 - (1 / 2 : ℝ)) / (1 + (1 / 2 : ℝ))) * (r ^ 2 / 2) =
      -π * sTheta (1 / 2) * r ^ 2 := by
    unfold sTheta; ring
  rw [hexp] at hbd
  calc |lagPsi (1 / 2) m (r ^ 2 / 2)| * spinV1 a r
      ≤ ((1 - (1 / 2 : ℝ)) ^ (-(1 / 2 : ℝ)) * (1 / 2 : ℝ)⁻¹ ^ m *
          Real.exp (-π * sTheta (1 / 2) * r ^ 2)) * spinV1 a r :=
        mul_le_mul_of_nonneg_right hbd (spinV1_nonneg ha r)
    _ = _ := by ring

/-- Termwise 1D Cardy integration of the Laguerre generating series for `q̃_a(φ(ϖ))` on `|ϖ| < θ`. -/
theorem hasSum_lagCardyInt_spinVacuumQTilde {a θ : ℝ} (ha : 2 ≤ a) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {ϖ : ℝ} (hϖ : |ϖ| < θ) :
    HasSum (fun m : ℕ => spinLagCardyInt a m * ϖ ^ m)
      ((1 - ϖ) ^ (-(1 / 2 : ℝ)) * spinVacuumQTilde a (cayleyBeta ϖ)) := by
  have hs0 : 0 < sTheta θ := sTheta_pos hθ0 hθ1
  have hϖ1 : |ϖ| < 1 := hϖ.trans hθ1
  have hβ_pos : 0 < cayleyBeta ϖ := by
    unfold cayleyBeta
    have h1 : 0 < 1 - ϖ := by linarith only [(abs_lt.1 hϖ1).2]
    have h2 : 0 < 1 + ϖ := by linarith only [(abs_lt.1 hϖ1).1]
    exact div_pos h2 h1
  have hbase := (spin_gaussian_V1 ha hs0).1
  let F : ℕ → ℝ → ℝ := fun m r => (lagPsi (1 / 2) m (r ^ 2 / 2) * ϖ ^ m) * spinV1 a r
  have hF_int : ∀ m : ℕ, Integrable (F m) := fun m => by
    have h := (integrable_lagPsi_spinV1 ha m).const_mul (ϖ ^ m)
    refine h.congr (Eventually.of_forall fun r => ?_)
    dsimp only [F]; ring
  set A : ℝ := (1 - θ) ^ (-(1 / 2 : ℝ))
  set I : ℝ := ∫ r : ℝ, Real.exp (-π * sTheta θ * r ^ 2) * spinV1 a r
  have hI_nn : 0 ≤ I := integral_nonneg fun r =>
    mul_nonneg (Real.exp_pos _).le (spinV1_nonneg ha r)
  set q : ℝ := |ϖ| / θ
  have hq0 : 0 ≤ q := div_nonneg (abs_nonneg _) hθ0.le
  have hq1 : q < 1 := (div_lt_one hθ0).mpr hϖ
  have hF_norm : ∀ m : ℕ, ∫ r : ℝ, ‖F m r‖ ≤ (A * I) * q ^ m := by
    intro m
    have hdom : ∀ r : ℝ, ‖F m r‖ ≤
        (A * q ^ m) * (Real.exp (-π * sTheta θ * r ^ 2) * spinV1 a r) := by
      intro r
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (spinV1_nonneg ha r)]
      have hbd := abs_lagPsi_le (w := 1 / 2) (by norm_num) hθ0 hθ1
        (show 0 ≤ r ^ 2 / 2 by positivity) m
      have hexp : -2 * π * ((1 - θ) / (1 + θ)) * (r ^ 2 / 2) = -π * sTheta θ * r ^ 2 := by
        unfold sTheta; ring
      rw [hexp] at hbd
      have hqm : q ^ m = |ϖ| ^ m * θ⁻¹ ^ m := by dsimp only [q]; rw [div_eq_mul_inv, mul_pow]
      calc |lagPsi (1 / 2) m (r ^ 2 / 2)| * |ϖ| ^ m * spinV1 a r
          ≤ (A * θ⁻¹ ^ m * Real.exp (-π * sTheta θ * r ^ 2)) * |ϖ| ^ m * spinV1 a r :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hbd (pow_nonneg (abs_nonneg _) m))
              (spinV1_nonneg ha r)
        _ = A * (|ϖ| ^ m * θ⁻¹ ^ m) * (Real.exp (-π * sTheta θ * r ^ 2) * spinV1 a r) := by ring
        _ = _ := by rw [← hqm]
    have hle := integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hbase.const_mul (A * q ^ m)) (Eventually.of_forall hdom)
    rw [integral_const_mul] at hle
    calc _ ≤ (A * q ^ m) * I := hle
      _ = (A * I) * q ^ m := by ring
  have hsumm : Summable fun m : ℕ => ∫ r : ℝ, ‖F m r‖ :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hF_norm
      ((summable_geometric_of_lt_one hq0 hq1).mul_left (A * I))
  have hHas := hasSum_integral_of_summable_integral_norm hF_int hsumm
  have hpt : ∀ r : ℝ, ∑' m : ℕ, F m r =
      (1 - ϖ) ^ (-(1 / 2 : ℝ)) * (Real.exp (-π * cayleyBeta ϖ * r ^ 2) * spinV1 a r) := by
    intro r
    have h1 := (hasSum_lagPsi_spinThermE (r ^ 2 / 2) hϖ1).mul_right (spinV1 a r)
    rw [h1.tsum_eq]
    unfold spinThermE
    have he : -2 * π * cayleyBeta ϖ * (r ^ 2 / 2) = -π * cayleyBeta ϖ * r ^ 2 := by ring
    rw [he]; ring
  have hval : ∫ r : ℝ, ∑' m : ℕ, F m r =
      (1 - ϖ) ^ (-(1 / 2 : ℝ)) * spinVacuumQTilde a (cayleyBeta ϖ) := by
    simp_rw [hpt]
    rw [integral_const_mul, (spin_gaussian_V1 ha hβ_pos).2]
    rfl
  rw [hval] at hHas
  convert hHas using 1
  ext m
  dsimp only [F, spinLagCardyInt]
  have hrw : (fun r : ℝ => lagPsi (1 / 2) m (r ^ 2 / 2) * ϖ ^ m * spinV1 a r) =
      fun r : ℝ => ϖ ^ m * (lagPsi (1 / 2) m (r ^ 2 / 2) * spinV1 a r) := by
    ext r; ring
  rw [hrw, integral_const_mul, mul_comm]

/-- Termwise 1D Cardy integration of the Laguerre generating series for `q_a(φ(ϖ))` on `|ϖ| < θ`. -/
theorem hasSum_lagCardyInt_spinVacuumQ {a θ : ℝ} (ha : 2 ≤ a) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {ϖ : ℝ} (hϖ : |ϖ| < θ) :
    HasSum (fun m : ℕ => ((-1 : ℝ) ^ m * spinLagCardyInt a m) * ϖ ^ m)
      ((1 - ϖ) ^ (-(1 / 2 : ℝ)) * spinVacuumQ a (cayleyBeta ϖ)) := by
  have hϖ1 : |ϖ| < 1 := hϖ.trans hθ1
  have h1 : 0 < 1 - ϖ := by linarith only [(abs_lt.1 hϖ1).2]
  have h2 : 0 < 1 + ϖ := by linarith only [(abs_lt.1 hϖ1).1]
  have h := hasSum_lagCardyInt_spinVacuumQTilde ha hθ0 hθ1 (ϖ := -ϖ) (by rwa [abs_neg])
  convert h using 1
  · ext m
    rw [neg_eq_neg_one_mul ϖ, mul_pow]
    ring
  · unfold spinVacuumQTilde cayleyBeta
    have hinv : ((1 + -ϖ) / (1 - -ϖ))⁻¹ = (1 + ϖ) / (1 - ϖ) := by
      rw [inv_div]
      congr 1
      ring
    have hpos : 0 < (1 + -ϖ) / (1 - -ϖ) := div_pos (by linarith only [h1]) (by linarith only [h2])
    have hpow : (1 - -ϖ) ^ (-(1 / 2 : ℝ)) * ((1 + -ϖ) / (1 - -ϖ)) ^ (-(1 / 2 : ℝ)) =
        (1 - ϖ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.mul_rpow (by linarith only [h2]) hpos.le]
      congr 1
      have hne : 1 - -ϖ ≠ 0 := by linarith only [h2]
      field_simp [hne]; ring
    rw [hinv, ← mul_assoc, hpow]

/-- Forward 1D expansion of `q̃_a^{(k)}(1)` in the Cardy Laguerre integrals `I_m(a)`. -/
theorem iteratedDeriv_spinVacuumQTilde_one {a : ℝ} (ha : 2 ≤ a) (k : ℕ) :
    iteratedDeriv k (spinVacuumQTilde a) 1 =
      ∑ m ∈ Finset.range (k + 1), cayleyToDerivCoef k m * spinLagCardyInt a m :=
  iteratedDeriv_one_eq_sum_cayley (r := 1 / 2) (by norm_num) (by norm_num)
    (contDiffAt_spinVacuumQTilde a one_ne_zero k)
    (fun _ hϖ => hasSum_lagCardyInt_spinVacuumQTilde ha (θ := 1 / 2) (by norm_num) (by norm_num) hϖ)

/-- Forward 1D expansion of `q_a^{(k)}(1)` in `(-1)^m I_m(a)`. -/
theorem iteratedDeriv_spinVacuumQ_one {a : ℝ} (ha : 2 ≤ a) (k : ℕ) :
    iteratedDeriv k (spinVacuumQ a) 1 =
      ∑ m ∈ Finset.range (k + 1), cayleyToDerivCoef k m * ((-1 : ℝ) ^ m * spinLagCardyInt a m) :=
  iteratedDeriv_one_eq_sum_cayley (r := 1 / 2) (by norm_num) (by norm_num)
    (contDiffAt_spinVacuumQ a k)
    (fun _ hϖ => hasSum_lagCardyInt_spinVacuumQ ha (θ := 1 / 2) (by norm_num) (by norm_num) hϖ)

/-- Factorisation of `spinVacT a (ψ_m ⊗ ψ_n)` into `-I_m(a) I_n(a)`. -/
theorem spinVacT_lagPsi_prod (a : ℝ) (m n : ℕ) :
    spinVacT a (fun p => lagPsi (1 / 2) m p.1 * lagPsi (1 / 2) n p.2) =
      -(spinLagCardyInt a m * spinLagCardyInt a n) := by
  unfold spinVacT spinPhiVac spinLiftTToR spinLagCardyInt
  congr 1
  rw [Measure.volume_eq_prod ℝ ℝ]
  have hpt : (fun p : ℝ × ℝ =>
      lagPsi (1 / 2) m (p.1 ^ 2 / 2) * lagPsi (1 / 2) n (p.2 ^ 2 / 2) *
        spinV1 a p.1 * spinV1 a p.2) =
      fun p => (lagPsi (1 / 2) m (p.1 ^ 2 / 2) * spinV1 a p.1) *
        (lagPsi (1 / 2) n (p.2 ^ 2 / 2) * spinV1 a p.2) := by
    ext p; ring
  rw [hpt]
  exact integral_prod_mul
    (f := fun r => lagPsi (1 / 2) m (r ^ 2 / 2) * spinV1 a r)
    (g := fun r => lagPsi (1 / 2) n (r ^ 2 / 2) * spinV1 a r)

/-- **Piece 4 main identity (termwise differentiation under the vacuum integral)**:
for `a ≥ 2` and all `k, l : ℕ`,
`∂_{β_L}^k ∂_{β_R}^l X_{β_L, β_R, vac}|_{β_L=β_R=1} = spinVacT a (D^{k,l})`. -/
theorem spinDerivVacBasis_eq_spinVacT {a : ℝ} (ha : 2 ≤ a) (k l : ℕ) :
    spinDerivVacBasis a k l = spinVacT a (spinDerivBasis k l) := by
  have hvac : spinDerivVacBasis a k l =
      ∑ m ∈ Finset.range (k + 1), ∑ n ∈ Finset.range (l + 1),
        if Odd (m + n) then
          (2 * cayleyToDerivCoef k m * cayleyToDerivCoef l n) *
            (-(spinLagCardyInt a m * spinLagCardyInt a n))
        else 0 := by
    rw [spinDerivVacBasis_eq_prod_sub,
      iteratedDeriv_spinVacuumQ_one ha, iteratedDeriv_spinVacuumQ_one ha,
      iteratedDeriv_spinVacuumQTilde_one ha, iteratedDeriv_spinVacuumQTilde_one ha]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hpow : (-1 : ℝ) ^ m * (-1 : ℝ) ^ n = (-1 : ℝ) ^ (m + n) := (pow_add (-1 : ℝ) m n).symm
    split_ifs with hodd
    · have hneg : (-1 : ℝ) ^ (m + n) = -1 := hodd.neg_one_pow
      linear_combination
        (cayleyToDerivCoef k m * cayleyToDerivCoef l n *
          spinLagCardyInt a m * spinLagCardyInt a n) * (hpow.trans hneg)
    · have heven : Even (m + n) := Nat.not_odd_iff_even.mp hodd
      have hpos : (-1 : ℝ) ^ (m + n) = 1 := heven.neg_one_pow
      linear_combination
        (cayleyToDerivCoef k m * cayleyToDerivCoef l n *
          spinLagCardyInt a m * spinLagCardyInt a n) * (hpow.trans hpos)
  have hfun : spinDerivBasis k l =
      ∑ m ∈ Finset.range (k + 1), ∑ n ∈ Finset.range (l + 1),
        if Odd (m + n) then
          (2 * cayleyToDerivCoef k m * cayleyToDerivCoef l n) •
            (fun p : ℝ × ℝ => lagPsi (1 / 2) m p.1 * lagPsi (1 / 2) n p.2)
        else (0 : ℝ × ℝ → ℝ) := by
    ext p
    rw [spinDerivBasis_eq_sum_lagPsi]
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  have hmem : ∀ m ∈ Finset.range (k + 1), ∀ n ∈ Finset.range (l + 1),
      (if Odd (m + n) then
        (2 * cayleyToDerivCoef k m * cayleyToDerivCoef l n) •
          (fun p : ℝ × ℝ => lagPsi (1 / 2) m p.1 * lagPsi (1 / 2) n p.2)
       else (0 : ℝ × ℝ → ℝ)) ∈ spinDerivSpace (k + l) := by
    intro m hm n hn
    rw [spinDerivSpace_eq_oddLagRawSpace]
    split_ifs with hodd
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hnl : n ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      exact ⟨m, n, hodd, by omega, rfl⟩
    · exact Submodule.zero_mem _
  rw [hvac, hfun]
  rw [spinVacT_sum_of_mem_derivSpace ha (P := k + l) _ _ fun m hm =>
    Submodule.sum_mem _ fun n hn => hmem m hm n hn]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [spinVacT_sum_of_mem_derivSpace ha (P := k + l) _ _ fun n hn => hmem m hm n hn]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs with hodd
  · rw [spinVacT_smul, spinVacT_lagPsi_prod]
  · simp [spinVacT, spinPhiVac, spinLiftTToR]

/-! ### Finite-order derivative programmes and equality with `spinLagThrN` -/

/-- Index set `{(k, l) : k + l ≤ P}` of partial derivatives of total order at most `P`. -/
def spinDerivIdx (P : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (P + 1) ×ˢ Finset.range (P + 1)).filter (fun kl => kl.1 + kl.2 ≤ P)

/-- Finite linear combination of order-`≤ P` derivative functionals at `β_L = β_R = 1`:
`∑_{k+l ≤ P} c_{k,l} ∂_{β_L}^k ∂_{β_R}^l X_{β_L, β_R}|_{β_L=β_R=1}`. -/
noncomputable def spinDerivComb (P : ℕ) (c : ℕ × ℕ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ kl ∈ spinDerivIdx P, c kl * spinDerivBasis kl.1 kl.2 p

/-- Derivative vacuum value of `spinDerivComb P c`:
`∑_{k+l ≤ P} c_{k,l} ∂_{β_L}^k ∂_{β_R}^l X_{β_L, β_R, vac}|_{β_L=β_R=1}`. -/
noncomputable def spinDerivVacComb (a : ℝ) (P : ℕ) (c : ℕ × ℕ → ℝ) : ℝ :=
  ∑ kl ∈ spinDerivIdx P, c kl * spinDerivVacBasis a kl.1 kl.2

lemma spinDerivComb_mem_derivSpace (P : ℕ) (c : ℕ × ℕ → ℝ) :
    spinDerivComb P c ∈ spinDerivSpace P := by
  have hfun : spinDerivComb P c =
      ∑ kl ∈ spinDerivIdx P, c kl • spinDerivBasis kl.1 kl.2 := by
    ext p; simp [spinDerivComb, Finset.sum_apply]
  rw [hfun]
  refine Submodule.sum_mem _ fun kl hkl => ?_
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨kl.1, kl.2, (Finset.mem_filter.mp hkl).2, rfl⟩

lemma mem_derivSpace_iff_exists_comb (P : ℕ) (Φ : ℝ × ℝ → ℝ) :
    Φ ∈ spinDerivSpace P ↔ ∃ c : ℕ × ℕ → ℝ, Φ = spinDerivComb P c := by
  constructor
  · intro hΦ
    refine Submodule.span_induction
      (p := fun f _ => ∃ c : ℕ × ℕ → ℝ, f = spinDerivComb P c) ?_ ?_ ?_ ?_ hΦ
    · rintro f ⟨k, l, hkl, rfl⟩
      refine ⟨fun xy => if xy = (k, l) then 1 else 0, ?_⟩
      ext p
      unfold spinDerivComb
      have hmem : (k, l) ∈ spinDerivIdx P := by
        simp only [spinDerivIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      rw [Finset.sum_eq_single (k, l)]
      · simp
      · intro b _ hb; simp [hb]
      · intro hnot; exact absurd hmem hnot
    · refine ⟨0, ?_⟩
      ext p; simp [spinDerivComb]
    · rintro f g _ _ ⟨cf, rfl⟩ ⟨cg, rfl⟩
      refine ⟨cf + cg, ?_⟩
      ext p; simp [spinDerivComb, add_mul, Finset.sum_add_distrib]
    · rintro r f _ ⟨cf, rfl⟩
      refine ⟨fun kl => r * cf kl, ?_⟩
      ext p; simp [spinDerivComb, Finset.mul_sum, mul_assoc]
  · rintro ⟨c, rfl⟩
    exact spinDerivComb_mem_derivSpace P c

/-- The derivative vacuum value of any finite-order derivative functional equals `spinVacT a`. -/
theorem spinDerivVacComb_eq_spinVacT {a : ℝ} (ha : 2 ≤ a) (P : ℕ) (c : ℕ × ℕ → ℝ) :
    spinDerivVacComb a P c = spinVacT a (spinDerivComb P c) := by
  have hfun : spinDerivComb P c = ∑ kl ∈ spinDerivIdx P, c kl • spinDerivBasis kl.1 kl.2 := by
    ext p; simp [spinDerivComb, Finset.sum_apply]
  rw [hfun]
  rw [spinVacT_sum_of_mem_derivSpace ha (P := P) (spinDerivIdx P)
    (fun kl => c kl • spinDerivBasis kl.1 kl.2) fun kl hkl =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨kl.1, kl.2, (Finset.mem_filter.mp hkl).2, rfl⟩)]
  unfold spinDerivVacComb
  refine Finset.sum_congr rfl fun kl _ => ?_
  rw [spinVacT_smul, spinDerivVacBasis_eq_spinVacT ha]

/-- Feasibility of a finite-order derivative functional (order `≤ P`, with coefficients `c`) on
`X ⊆ ℝ × ℝ`: nonnegative on `X`, with strictly positive derivative vacuum value. -/
def spinDerivFeasible (a : ℝ) (P : ℕ) (X : Set (ℝ × ℝ)) (c : ℕ × ℕ → ℝ) : Prop :=
  (∀ p ∈ X, 0 ≤ spinDerivComb P c p) ∧ 0 < spinDerivVacComb a P c

/-- Optimal threshold `T_{Ω,F}^{deriv,P}` of order-`P` derivative-functional linear programmes
on `F ∪ Ω(T)`, in `[0, ∞]`. -/
noncomputable def spinDerivThr (a : ℝ) (Ω F : Set (ℝ × ℝ)) (P : ℕ) : ℝ≥0∞ :=
  ⨅ (T : ℝ) (_ : 0 < T ∧ ∃ c, spinDerivFeasible a P (F ∪ spinConeSlice Ω T) c),
    ENNReal.ofReal T

/-- On any swap-invariant set `X`, feasibility of an order-`P` derivative functional is equivalent
to feasibility of an order-`P` swap-symmetric odd Laguerre polynomial (`a ≥ 2`). -/
theorem exists_spinDerivFeasible_iff_oddLag {a : ℝ} (ha : 2 ≤ a) (P : ℕ) {X : Set (ℝ × ℝ)}
    (hX : IsSwapInvariantSet X) :
    (∃ c, spinDerivFeasible a P X c) ↔ (∃ q, spinOddLagFeasible a P X q) := by
  constructor
  · rintro ⟨c, hnn, hvac⟩
    have hmem : spinDerivComb P c ∈ spinDerivSpace P := spinDerivComb_mem_derivSpace P c
    have hsym_mem : spinSwapSymLinear (spinDerivComb P c) ∈
        Submodule.map spinExpMulLinear (spinOddLagPolySpace P) := by
      rw [← spinSwapSym_map_derivSpace]
      exact Submodule.mem_map_of_mem hmem
    obtain ⟨q, hq_mem, hq_eq⟩ := Submodule.mem_map.mp hsym_mem
    refine ⟨q, hq_mem, fun p hp => ?_, ?_⟩
    · have hev := congrFun hq_eq p
      change Real.exp (-2 * π * (p.1 + p.2)) * q p =
        (1 / 2 : ℝ) * (spinDerivComb P c p + spinDerivComb P c p.swap) at hev
      rw [hev]
      linarith only [hnn p hp, hnn p.swap (hX p hp)]
    · have heq : (fun p : ℝ × ℝ => Real.exp (-2 * π * (p.1 + p.2)) * q p) =
          spinSwapSymLinear (spinDerivComb P c) := hq_eq
      rw [heq, spinVacT_swapSym_of_mem_derivSpace ha hmem, ← spinDerivVacComb_eq_spinVacT ha]
      exact hvac
  · rintro ⟨q, hq_mem, hq_nn, hq_vac⟩
    have hmem : spinExpMulLinear q ∈ spinDerivSpace P :=
      exp_mul_oddLagPolySpace_le_derivSpace P (Submodule.mem_map_of_mem hq_mem)
    obtain ⟨c, hc⟩ := (mem_derivSpace_iff_exists_comb P _).mp hmem
    refine ⟨c, fun p hp => ?_, ?_⟩
    · have hev := congrFun hc p
      change Real.exp (-2 * π * (p.1 + p.2)) * q p = spinDerivComb P c p at hev
      rw [← hev]
      exact hq_nn p hp
    · rw [spinDerivVacComb_eq_spinVacT ha, ← hc]
      exact hq_vac

/-- **Exact identification of thresholds**: for `a ≥ 2`, swap-invariant `Ω`, `F`, and every
order `P : ℕ`, `spinDerivThr a Ω F P = spinLagThrN a Ω F P`. -/
theorem spinDerivThr_eq_spinLagThrN {a : ℝ} (ha : 2 ≤ a) {Ω F : Set (ℝ × ℝ)}
    (hΩ : IsSwapInvariantSet Ω) (hF : IsSwapInvariantSet F) (P : ℕ) :
    spinDerivThr a Ω F P = spinLagThrN a Ω F P := by
  unfold spinDerivThr spinLagThrN
  refine iInf_congr fun T => ?_
  have hswap : IsSwapInvariantSet (F ∪ spinConeSlice Ω T) := by
    intro p hp
    rcases hp with h | h
    · exact Or.inl (hF p h)
    · exact Or.inr (isSwapInvariantSet_spinConeSlice hΩ T p h)
  have hiff : (0 < T ∧ ∃ c, spinDerivFeasible a P (F ∪ spinConeSlice Ω T) c) ↔
      (0 < T ∧ ∃ q, spinOddLagFeasible a P (F ∪ spinConeSlice Ω T) q) :=
    and_congr_right fun _ => exists_spinDerivFeasible_iff_oddLag ha P hswap
  simp only [hiff]

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinDerivVacBasis_eq_spinVacT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinDerivVacBasis_eq_spinVacT

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinDerivVacComb_eq_spinVacT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinDerivVacComb_eq_spinVacT

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinDerivThr_eq_spinLagThrN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinDerivThr_eq_spinLagThrN

end FormalResearch.ModularBootstrap.Spin
