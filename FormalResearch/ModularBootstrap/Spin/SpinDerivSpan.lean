module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinDerivCayley

/-!
# Two-variable derivative functionals, swap-symmetrisation, and Laguerre span (`isl:finite`)

Piece 3 and Piece 4 for `isl:finite` (`spinning_integer_overview.tex`, Corollary ISL-F):
- Nested derivatives `spinDerivBasis k l` of `spinThermalX` at `β_L = β_R = 1`, factorization into
  `E^{(k)} ⊗ E^{(l)} - Ẽ^{(k)} ⊗ Ẽ^{(l)}`, and the swap identity `D^{k,l}(t_R, t_L) = D^{l,k}(t_L, t_R)`.
- Exact equality of spans:
  `spinDerivSpace P = spinOddLagRawSpace P`, and
  `swapsym(spinDerivSpace P) = e^{-2π(t_L + t_R)} · spinOddLagPolySpace P`.
- Swap-invariance and linearity of `spinVacT` on `spinDerivSpace P`.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set Finset
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.LP

/-! ### Piece 3: Two-variable derivative basis, swap identity, and Laguerre span -/

/-- `(k, l)`-th derivative of the real-temperature crossing kernel `X_{β_L, β_R}` at
`β_L = β_R = 1`: `D^{k,l}(t_L, t_R) = ∂_{β_L}^k ∂_{β_R}^l X_{β_L, β_R}(t_L, t_R)|_{β_L=β_R=1}`. -/
noncomputable def spinDerivBasis (k l : ℕ) (p : ℝ × ℝ) : ℝ :=
  iteratedDeriv k (fun βL => iteratedDeriv l (fun βR => spinThermalX βL βR p.1 p.2) 1) 1

private lemma spinThermalX_eq_prod_sub {βL βR : ℝ} (hβL : 0 < βL) (hβR : 0 < βR) (tL tR : ℝ) :
    spinThermalX βL βR tL tR =
      spinThermE tL βL * spinThermE tR βR - spinThermETilde tL βL * spinThermETilde tR βR := by
  unfold spinThermalX spinThermE spinThermETilde
  have he1 : Real.exp (-2 * π * (βL * tL + βR * tR)) =
      Real.exp (-2 * π * βL * tL) * Real.exp (-2 * π * βR * tR) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-2 * π * (tL / βL + tR / βR)) =
      Real.exp (-2 * π * tL / βL) * Real.exp (-2 * π * tR / βR) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpow : (βL * βR) ^ (-(1 / 2 : ℝ)) = βL ^ (-(1 / 2 : ℝ)) * βR ^ (-(1 / 2 : ℝ)) :=
    Real.mul_rpow hβL.le hβR.le
  rw [he1, he2, hpow]
  ring

/-- **Factorisation of nested derivatives**: `D^{k,l} = E^{(k)} ⊗ E^{(l)} - Ẽ^{(k)} ⊗ Ẽ^{(l)}`. -/
theorem spinDerivBasis_eq_prod_sub (k l : ℕ) (p : ℝ × ℝ) :
    spinDerivBasis k l p =
      iteratedDeriv k (spinThermE p.1) 1 * iteratedDeriv l (spinThermE p.2) 1 -
      iteratedDeriv k (spinThermETilde p.1) 1 * iteratedDeriv l (spinThermETilde p.2) 1 := by
  unfold spinDerivBasis
  have hinner : ∀ βL : ℝ, 0 < βL →
      iteratedDeriv l (fun βR => spinThermalX βL βR p.1 p.2) 1 =
        spinThermE p.1 βL * iteratedDeriv l (spinThermE p.2) 1 -
        spinThermETilde p.1 βL * iteratedDeriv l (spinThermETilde p.2) 1 := by
    intro βL hβL
    have heq : (fun βR => spinThermalX βL βR p.1 p.2) =ᶠ[𝓝 (1 : ℝ)]
        (fun βR => spinThermE p.1 βL * spinThermE p.2 βR -
          spinThermETilde p.1 βL * spinThermETilde p.2 βR) := by
      filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) ∈ Set.Ioi (0 : ℝ))] with βR hβR
      exact spinThermalX_eq_prod_sub hβL hβR p.1 p.2
    rw [heq.iteratedDeriv_eq l]
    have h1 : ContDiffAt ℝ l (fun βR => spinThermE p.1 βL * spinThermE p.2 βR) 1 :=
      contDiffAt_const.mul (contDiffAt_spinThermE p.2 l)
    have h2 : ContDiffAt ℝ l (fun βR => spinThermETilde p.1 βL * spinThermETilde p.2 βR) 1 :=
      contDiffAt_const.mul (contDiffAt_spinThermETilde p.2 one_ne_zero l)
    rw [show (fun βR => spinThermE p.1 βL * spinThermE p.2 βR -
          spinThermETilde p.1 βL * spinThermETilde p.2 βR) =
        (fun βR => spinThermE p.1 βL * spinThermE p.2 βR) -
        (fun βR => spinThermETilde p.1 βL * spinThermETilde p.2 βR) from rfl,
      iteratedDeriv_sub h1 h2, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  have houter : (fun βL => iteratedDeriv l (fun βR => spinThermalX βL βR p.1 p.2) 1) =ᶠ[𝓝 (1 : ℝ)]
      (fun βL => spinThermE p.1 βL * iteratedDeriv l (spinThermE p.2) 1 -
        spinThermETilde p.1 βL * iteratedDeriv l (spinThermETilde p.2) 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) ∈ Set.Ioi (0 : ℝ))] with βL hβL
    exact hinner βL hβL
  rw [houter.iteratedDeriv_eq k]
  have h1 : ContDiffAt ℝ k (fun βL => spinThermE p.1 βL * iteratedDeriv l (spinThermE p.2) 1) 1 :=
    (contDiffAt_spinThermE p.1 k).mul contDiffAt_const
  have h2 : ContDiffAt ℝ k
      (fun βL => spinThermETilde p.1 βL * iteratedDeriv l (spinThermETilde p.2) 1) 1 :=
    (contDiffAt_spinThermETilde p.1 one_ne_zero k).mul contDiffAt_const
  rw [show (fun βL => spinThermE p.1 βL * iteratedDeriv l (spinThermE p.2) 1 -
        spinThermETilde p.1 βL * iteratedDeriv l (spinThermETilde p.2) 1) =
      (fun βL => spinThermE p.1 βL * iteratedDeriv l (spinThermE p.2) 1) -
      (fun βL => spinThermETilde p.1 βL * iteratedDeriv l (spinThermETilde p.2) 1) from rfl,
    iteratedDeriv_sub h1 h2, iteratedDeriv_mul_const_field, iteratedDeriv_mul_const_field]

/-- **Swap identity**: `D^{k,l}(t_R, t_L) = D^{l,k}(t_L, t_R)`. -/
theorem spinDerivBasis_swap (k l : ℕ) (p : ℝ × ℝ) :
    spinDerivBasis k l p.swap = spinDerivBasis l k p := by
  rw [spinDerivBasis_eq_prod_sub, spinDerivBasis_eq_prod_sub]
  simp only [Prod.fst_swap, Prod.snd_swap]
  ring

/-- Forward expansion of `D^{k,l}` in odd Laguerre products `ψ_m ⊗ ψ_n` with `m ≤ k, n ≤ l`. -/
theorem spinDerivBasis_eq_sum_lagPsi (k l : ℕ) (p : ℝ × ℝ) :
    spinDerivBasis k l p =
      ∑ m ∈ Finset.range (k + 1), ∑ n ∈ Finset.range (l + 1),
        if Odd (m + n) then
          (2 * cayleyToDerivCoef k m * cayleyToDerivCoef l n) *
            (lagPsi (1 / 2) m p.1 * lagPsi (1 / 2) n p.2)
        else 0 := by
  rw [spinDerivBasis_eq_prod_sub,
    iteratedDeriv_spinThermE_one, iteratedDeriv_spinThermE_one,
    iteratedDeriv_spinThermETilde_one, iteratedDeriv_spinThermETilde_one]
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hpow : (-1 : ℝ) ^ m * (-1 : ℝ) ^ n = (-1 : ℝ) ^ (m + n) := (pow_add (-1 : ℝ) m n).symm
  split_ifs with hodd
  · have hneg : (-1 : ℝ) ^ (m + n) = -1 := hodd.neg_one_pow
    linear_combination
      -(cayleyToDerivCoef k m * cayleyToDerivCoef l n *
        lagPsi (1 / 2) m p.1 * lagPsi (1 / 2) n p.2) * (hpow.trans hneg)
  · have heven : Even (m + n) := Nat.not_odd_iff_even.mp hodd
    have hpos : (-1 : ℝ) ^ (m + n) = 1 := heven.neg_one_pow
    linear_combination
      -(cayleyToDerivCoef k m * cayleyToDerivCoef l n *
        lagPsi (1 / 2) m p.1 * lagPsi (1 / 2) n p.2) * (hpow.trans hpos)

/-- Reverse expansion of an odd Laguerre product `ψ_m ⊗ ψ_n` (`m + n` odd) in `D^{k,l}` with
`k ≤ m, l ≤ n`. -/
theorem lagPsi_mul_eq_sum_spinDerivBasis {m n : ℕ} (hmn : Odd (m + n)) (p : ℝ × ℝ) :
    lagPsi (1 / 2) m p.1 * lagPsi (1 / 2) n p.2 =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        ((1 / 2 : ℝ) * derivToCayleyCoef m k * derivToCayleyCoef n l) *
          spinDerivBasis k l p := by
  have hE1 := lagPsi_eq_sum_iteratedDeriv_spinThermE p.1 m
  have hE2 := lagPsi_eq_sum_iteratedDeriv_spinThermE p.2 n
  have hT1 := neg_one_pow_mul_lagPsi_eq_sum_iteratedDeriv_spinThermETilde p.1 m
  have hT2 := neg_one_pow_mul_lagPsi_eq_sum_iteratedDeriv_spinThermETilde p.2 n
  have hneg : (-1 : ℝ) ^ m * (-1 : ℝ) ^ n = -1 := by
    rw [← pow_add, hmn.neg_one_pow]
  have h2 : 2 * (lagPsi (1 / 2) m p.1 * lagPsi (1 / 2) n p.2) =
      (lagPsi (1 / 2) m p.1 * lagPsi (1 / 2) n p.2) -
      ((-1 : ℝ) ^ m * lagPsi (1 / 2) m p.1) * ((-1 : ℝ) ^ n * lagPsi (1 / 2) n p.2) := by
    linear_combination (lagPsi (1 / 2) m p.1 * lagPsi (1 / 2) n p.2) * hneg
  have hdiff : 2 * (lagPsi (1 / 2) m p.1 * lagPsi (1 / 2) n p.2) =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        (derivToCayleyCoef m k * derivToCayleyCoef n l) * spinDerivBasis k l p := by
    rw [h2, hT1, hT2, hE1, hE2, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [spinDerivBasis_eq_prod_sub]
    ring
  calc lagPsi (1 / 2) m p.1 * lagPsi (1 / 2) n p.2
      = (1 / 2 : ℝ) * (2 * (lagPsi (1 / 2) m p.1 * lagPsi (1 / 2) n p.2)) := by ring
    _ = (1 / 2 : ℝ) * ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
          (derivToCayleyCoef m k * derivToCayleyCoef n l) * spinDerivBasis k l p := by rw [hdiff]
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring

/-! #### Span identifications -/

/-- Span of order-`≤ P` derivative functionals `D^{k,l}` (`k + l ≤ P`). -/
def spinDerivSpace (P : ℕ) : Submodule ℝ (ℝ × ℝ → ℝ) :=
  Submodule.span ℝ {f : ℝ × ℝ → ℝ | ∃ k l : ℕ, k + l ≤ P ∧ f = spinDerivBasis k l}

/-- Raw (un-symmetrised) span of odd Laguerre products `ψ_m ⊗ ψ_n` (`m + n` odd, `m + n ≤ P`). -/
def spinOddLagRawSpace (P : ℕ) : Submodule ℝ (ℝ × ℝ → ℝ) :=
  Submodule.span ℝ
    {f : ℝ × ℝ → ℝ | ∃ m n : ℕ, Odd (m + n) ∧ m + n ≤ P ∧
      f = fun p => lagPsi (1 / 2) m p.1 * lagPsi (1 / 2) n p.2}

/-- Swap-symmetrisation linear map `f ↦ ½ (f(t_L, t_R) + f(t_R, t_L))`. -/
noncomputable def spinSwapSymLinear : (ℝ × ℝ → ℝ) →ₗ[ℝ] (ℝ × ℝ → ℝ) where
  toFun f p := (1 / 2 : ℝ) * (f p + f p.swap)
  map_add' f g := by ext p; simp only [Pi.add_apply]; ring
  map_smul' c f := by ext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Exponential-weight multiplication map `q ↦ e^{-2π(t_L + t_R)} q`. -/
noncomputable def spinExpMulLinear : (ℝ × ℝ → ℝ) →ₗ[ℝ] (ℝ × ℝ → ℝ) where
  toFun q p := Real.exp (-2 * π * (p.1 + p.2)) * q p
  map_add' f g := by ext p; simp only [Pi.add_apply]; ring
  map_smul' c f := by ext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- **Exact span identification before symmetrisation**:
`span{D^{k,l} : k + l ≤ P} = span{ψ_m ⊗ ψ_n : m + n odd, m + n ≤ P}`. -/
theorem spinDerivSpace_eq_oddLagRawSpace (P : ℕ) :
    spinDerivSpace P = spinOddLagRawSpace P := by
  refine le_antisymm ?_ ?_
  · rw [spinDerivSpace, Submodule.span_le]
    rintro f ⟨k, l, hkl, rfl⟩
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
    rw [SetLike.mem_coe, hfun]
    refine Submodule.sum_mem _ fun m hm => Submodule.sum_mem _ fun n hn => ?_
    split_ifs with hodd
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hnl : n ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      exact ⟨m, n, hodd, by omega, rfl⟩
    · exact Submodule.zero_mem _
  · rw [spinOddLagRawSpace, Submodule.span_le]
    rintro f ⟨m, n, hodd, hmn, rfl⟩
    have hfun : (fun p : ℝ × ℝ => lagPsi (1 / 2) m p.1 * lagPsi (1 / 2) n p.2) =
        ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
          ((1 / 2 : ℝ) * derivToCayleyCoef m k * derivToCayleyCoef n l) •
            spinDerivBasis k l := by
      ext p
      rw [lagPsi_mul_eq_sum_spinDerivBasis hodd]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [SetLike.mem_coe, hfun]
    refine Submodule.sum_mem _ fun k hk => Submodule.sum_mem _ fun l hl => ?_
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    exact ⟨k, l, by omega, rfl⟩

/-- **Piece 3 main identity (`isl:finite`(c))**: the swap-symmetrised span of the order-`≤ P`
derivative functionals equals `e^{-2π(t_L + t_R)} · Q_P`. -/
theorem spinSwapSym_map_derivSpace (P : ℕ) :
    Submodule.map spinSwapSymLinear (spinDerivSpace P) =
      Submodule.map spinExpMulLinear (spinOddLagPolySpace P) := by
  rw [spinDerivSpace_eq_oddLagRawSpace, spinOddLagRawSpace, spinOddLagPolySpace,
    Submodule.map_span, Submodule.map_span]
  congr 1
  ext g
  constructor
  · rintro ⟨f, ⟨m, n, hodd, hmn, rfl⟩, rfl⟩
    refine ⟨spinOddLagPolyBasis m n, ⟨m, n, hodd, hmn, rfl⟩, ?_⟩
    ext p
    change Real.exp (-2 * π * (p.1 + p.2)) * spinOddLagPolyBasis m n p =
      (1 / 2 : ℝ) * (lagPsi (1 / 2) m p.1 * lagPsi (1 / 2) n p.2 +
        lagPsi (1 / 2) m p.2 * lagPsi (1 / 2) n p.1)
    exact exp_mul_spinOddLagPolyBasis m n p
  · rintro ⟨q, ⟨m, n, hodd, hmn, rfl⟩, rfl⟩
    refine ⟨fun p => lagPsi (1 / 2) m p.1 * lagPsi (1 / 2) n p.2, ⟨m, n, hodd, hmn, rfl⟩, ?_⟩
    ext p
    change (1 / 2 : ℝ) * (lagPsi (1 / 2) m p.1 * lagPsi (1 / 2) n p.2 +
        lagPsi (1 / 2) m p.2 * lagPsi (1 / 2) n p.1) =
      Real.exp (-2 * π * (p.1 + p.2)) * spinOddLagPolyBasis m n p
    exact (exp_mul_spinOddLagPolyBasis m n p).symm

/-- Every `e^{-2π(t_L + t_R)} q` with `q ∈ Q_P` lies inside `spinDerivSpace P`. -/
theorem exp_mul_oddLagPolySpace_le_derivSpace (P : ℕ) :
    Submodule.map spinExpMulLinear (spinOddLagPolySpace P) ≤ spinDerivSpace P := by
  rw [← spinSwapSym_map_derivSpace]
  rw [Submodule.map_le_iff_le_comap, spinDerivSpace, Submodule.span_le]
  rintro f ⟨k, l, hkl, rfl⟩
  change spinSwapSymLinear (spinDerivBasis k l) ∈ spinDerivSpace P
  have hsym : spinSwapSymLinear (spinDerivBasis k l) =
      (1 / 2 : ℝ) • (spinDerivBasis k l + spinDerivBasis l k) := by
    ext p
    simp only [spinSwapSymLinear, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, spinDerivBasis_swap]
  rw [hsym]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _
    (Submodule.subset_span ⟨k, l, hkl, rfl⟩)
    (Submodule.subset_span ⟨l, k, by omega, rfl⟩))

/-! #### Swap-invariance and linearity of `spinVacT` on `spinDerivSpace P` -/

/-- Swap-invariance of the Cardy vacuum functional `spinVacT` for every function `Φ`. -/
theorem spinVacT_comp_swap (a : ℝ) (Φ : ℝ × ℝ → ℝ) :
    spinVacT a (fun p => Φ p.swap) = spinVacT a Φ := by
  unfold spinVacT spinPhiVac spinLiftTToR
  congr 1
  rw [Measure.volume_eq_prod ℝ ℝ]
  have hmp : MeasurePreserving MeasurableEquiv.prodComm
      ((volume : Measure ℝ).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    Measure.measurePreserving_swap
  have h := hmp.integral_comp'
    (g := fun r : ℝ × ℝ => Φ (r.1 ^ 2 / 2, r.2 ^ 2 / 2) * spinV1 a r.1 * spinV1 a r.2)
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  change Φ (r.2 ^ 2 / 2, r.1 ^ 2 / 2) * spinV1 a r.1 * spinV1 a r.2 =
    Φ (r.2 ^ 2 / 2, r.1 ^ 2 / 2) * spinV1 a r.2 * spinV1 a r.1
  ring

/-- Every `Φ ∈ spinDerivSpace P` is integrable against the Cardy weight `V_1 ⊗ V_1` (`a ≥ 2`). -/
theorem spinDerivSpace_integrable_vac {a : ℝ} (ha : 2 ≤ a) {P : ℕ} {Φ : ℝ × ℝ → ℝ}
    (hΦ : Φ ∈ spinDerivSpace P) :
    Integrable (fun r : ℝ × ℝ => spinLiftTToR Φ r * spinV1 a r.1 * spinV1 a r.2) := by
  rw [spinDerivSpace_eq_oddLagRawSpace] at hΦ
  have hgen := (spin_tensor_cayley_vac ha (θ := 1 / 2) (by norm_num) (by norm_num)
    (ϖL := 0) (ϖR := 0) (by norm_num) (by norm_num)
    (βL := 1) (βR := 1) (by norm_num) (by norm_num)).1
  refine Submodule.span_induction
    (p := fun f _ => Integrable (fun r : ℝ × ℝ => spinLiftTToR f r * spinV1 a r.1 * spinV1 a r.2))
    ?_ ?_ ?_ ?_ hΦ
  · rintro f ⟨m, n, -, -, rfl⟩
    exact hgen m n
  · simp only [spinLiftTToR, Pi.zero_apply, zero_mul]
    exact integrable_zero _ _ _
  · intro f g _ _ hf hg
    have hpt : (fun r : ℝ × ℝ => spinLiftTToR (f + g) r * spinV1 a r.1 * spinV1 a r.2) =
        (fun r => spinLiftTToR f r * spinV1 a r.1 * spinV1 a r.2) +
        (fun r => spinLiftTToR g r * spinV1 a r.1 * spinV1 a r.2) := by
      ext r; simp only [spinLiftTToR, Pi.add_apply]; ring
    rw [hpt]
    exact hf.add hg
  · intro c f _ hf
    have hpt : (fun r : ℝ × ℝ => spinLiftTToR (c • f) r * spinV1 a r.1 * spinV1 a r.2) =
        fun r => c * (spinLiftTToR f r * spinV1 a r.1 * spinV1 a r.2) := by
      ext r; simp only [spinLiftTToR, Pi.smul_apply, smul_eq_mul]; ring
    rw [hpt]
    exact hf.const_mul c

/-- Linearity of `spinVacT a` on finite sums of elements of `spinDerivSpace P`. -/
theorem spinVacT_sum_of_mem_derivSpace {ι : Type*} [DecidableEq ι] {a : ℝ} (ha : 2 ≤ a) {P : ℕ}
    (s : Finset ι) (f : ι → ℝ × ℝ → ℝ) (hf : ∀ i ∈ s, f i ∈ spinDerivSpace P) :
    spinVacT a (∑ i ∈ s, f i) = ∑ i ∈ s, spinVacT a (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [spinVacT, spinPhiVac, spinLiftTToR]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have hj_mem : f j ∈ spinDerivSpace P := hf j (Finset.mem_insert_self j s)
    have hs_mem : ∑ i ∈ s, f i ∈ spinDerivSpace P :=
      Submodule.sum_mem _ fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h1 := spinDerivSpace_integrable_vac ha hj_mem
    have h2 := spinDerivSpace_integrable_vac ha hs_mem
    have hadd : spinVacT a (f j + ∑ i ∈ s, f i) = spinVacT a (f j) + spinVacT a (∑ i ∈ s, f i) := by
      unfold spinVacT spinPhiVac
      have hpt : (fun r : ℝ × ℝ => spinLiftTToR (f j + ∑ i ∈ s, f i) r *
            spinV1 a r.1 * spinV1 a r.2) =
          fun r => spinLiftTToR (f j) r * spinV1 a r.1 * spinV1 a r.2 +
            spinLiftTToR (∑ i ∈ s, f i) r * spinV1 a r.1 * spinV1 a r.2 := by
        ext r; simp only [spinLiftTToR, Pi.add_apply]; ring
      rw [hpt, integral_add h1 h2]
      ring
    rw [hadd, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Scalar homogeneity of `spinVacT a`. -/
theorem spinVacT_smul (a c : ℝ) (Φ : ℝ × ℝ → ℝ) :
    spinVacT a (c • Φ) = c * spinVacT a Φ := by
  unfold spinVacT spinPhiVac spinLiftTToR
  have hpt : (fun r : ℝ × ℝ => (c • Φ) (r.1 ^ 2 / 2, r.2 ^ 2 / 2) * spinV1 a r.1 * spinV1 a r.2) =
      fun r => c * (Φ (r.1 ^ 2 / 2, r.2 ^ 2 / 2) * spinV1 a r.1 * spinV1 a r.2) := by
    ext r; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hpt, integral_const_mul]
  ring

/-- Swap-symmetrisation preserves `spinVacT a` on `spinDerivSpace P` (`a ≥ 2`). -/
theorem spinVacT_swapSym_of_mem_derivSpace {a : ℝ} (ha : 2 ≤ a) {P : ℕ} {Φ : ℝ × ℝ → ℝ}
    (hΦ : Φ ∈ spinDerivSpace P) :
    spinVacT a (spinSwapSymLinear Φ) = spinVacT a Φ := by
  have hint := spinDerivSpace_integrable_vac ha hΦ
  have hint_swap : Integrable (fun r : ℝ × ℝ =>
      spinLiftTToR (fun p => Φ p.swap) r * spinV1 a r.1 * spinV1 a r.2) := by
    rw [Measure.volume_eq_prod ℝ ℝ] at hint ⊢
    have hmp : MeasurePreserving Prod.swap
        ((volume : Measure ℝ).prod (volume : Measure ℝ))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      Measure.measurePreserving_swap
    have hcomp := (hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).2 hint
    refine hcomp.congr (Eventually.of_forall fun r => ?_)
    simp only [Function.comp_apply, spinLiftTToR, Prod.fst_swap, Prod.snd_swap, Prod.swap_prod_mk]
    ring
  have hadd : spinVacT a (fun p => Φ p + Φ p.swap) =
      spinVacT a Φ + spinVacT a (fun p => Φ p.swap) := by
    unfold spinVacT spinPhiVac
    have hpt : (fun r : ℝ × ℝ => spinLiftTToR (fun p => Φ p + Φ p.swap) r *
          spinV1 a r.1 * spinV1 a r.2) =
        fun r => spinLiftTToR Φ r * spinV1 a r.1 * spinV1 a r.2 +
          spinLiftTToR (fun p => Φ p.swap) r * spinV1 a r.1 * spinV1 a r.2 := by
      ext r; simp only [spinLiftTToR]; ring
    rw [hpt, integral_add hint hint_swap]
    ring
  have hsym : spinSwapSymLinear Φ = (1 / 2 : ℝ) • (fun p => Φ p + Φ p.swap) := by
    ext p; simp [spinSwapSymLinear]
  rw [hsym, spinVacT_smul, hadd, spinVacT_comp_swap]
  ring

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinDerivBasis_eq_prod_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinDerivBasis_eq_prod_sub

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinSwapSym_map_derivSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinSwapSym_map_derivSpace

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinVacT_swapSym_of_mem_derivSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinVacT_swapSym_of_mem_derivSpace

end FormalResearch.ModularBootstrap.Spin
