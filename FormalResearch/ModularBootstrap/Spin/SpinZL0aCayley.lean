module

public import FormalResearch.ModularBootstrap.Spin.SpinZL0aGauss
public import FormalResearch.ModularBootstrap.Spin.SpinDTensorCayley

/-!
# Odd Laguerre `M_2`-Density in `\overline{\mathcal A}_{\rm spin}` (`spinnotes:L0a`(2), Step II.5 & Headline)

Proves:
1. `exists_oddLag_approx_thermalXSym`: every symmetrised 2D thermal difference `spinThermalXSym βL βR`
   (`βL, βR > 0`) is an `M_2`-limit of finite odd Laguerre sums in `spinOddLagSpan`, via
   `spin_tensor_cayley_hasSum` and `abs_lagPsi_le`.
2. `exists_oddLag_approx_mehler` (Theorem B): for fixed `r ∈ [0, 1)` and `Φ ∈ SpinTestClass a`,
   `spinMehlerOp r Φ` is an `M_2`-limit of elements of `spinOddLagSpan`.
3. `spinZ_L0a_dense` (`spinnotes:L0a`(2), headline): for every `a ≥ 2`, `Φ ∈ SpinTestClass a`,
   and `ε > 0`, there exists `Ψ ∈ spinOddLagSpan` with `spinM2 a (Φ - Ψ) < ε`.
4. `spinZ_L0a_dense_certified`: corollary for `SpinCertifiedClass a`.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.LP

/-! ### Section 1: Odd Laguerre subspace `spinOddLagSpan` and `M_2` triangle inequality -/

/-- Real linear span `\mathcal L_{\rm odd}` of swap-symmetrised odd two-variable Laguerre basis
functions `spinOddLaguerreBasis m n` with `Odd (m + n)` (`spinnotes:L0a`). -/
def spinOddLagSpan : Submodule ℝ (ℝ × ℝ → ℝ) :=
  Submodule.span ℝ {f : ℝ × ℝ → ℝ | ∃ m n : ℕ, Odd (m + n) ∧ f = spinOddLaguerreBasis m n}

/-- Every element of `spinOddLagSpan` lies in the certified subclass `SpinCertifiedClass a`. -/
lemma spinOddLagSpan_subset_certified {a : ℝ} {Ψ : ℝ × ℝ → ℝ} (hΨ : Ψ ∈ spinOddLagSpan) :
    SpinCertifiedClass a Ψ :=
  Submodule.span_mono Set.subset_union_left hΨ

/-- Triangle inequality for `spinM2`. -/
lemma spinM2_sub_le_add {a : ℝ} (ha : 2 ≤ a) {f g h : ℝ × ℝ → ℝ}
    (hfg : Integrable (fun p : ℝ × ℝ => |f p - g p| * spinV1 a p.1 * spinV1 a p.2))
    (hgh : Integrable (fun p : ℝ × ℝ => |g p - h p| * spinV1 a p.1 * spinV1 a p.2))
    (hfh_m : AEStronglyMeasurable (fun p : ℝ × ℝ => f p - h p) volume) :
    Integrable (fun p : ℝ × ℝ => |f p - h p| * spinV1 a p.1 * spinV1 a p.2) ∧
      spinM2 a (fun p => f p - h p) ≤
        spinM2 a (fun p => f p - g p) + spinM2 a (fun p => g p - h p) := by
  have hpt : ∀ p : ℝ × ℝ,
      |f p - h p| * spinV1 a p.1 * spinV1 a p.2 ≤
        |f p - g p| * spinV1 a p.1 * spinV1 a p.2 +
        |g p - h p| * spinV1 a p.1 * spinV1 a p.2 := by
    intro p
    have htri : |f p - h p| ≤ |f p - g p| + |g p - h p| := by
      have : f p - h p = (f p - g p) + (g p - h p) := by ring
      rw [this]; exact abs_add_le _ _
    have hv1 := spinV1_nonneg ha p.1
    have hv2 := spinV1_nonneg ha p.2
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htri hv1) hv2
    linarith
  have hfh_int : Integrable (fun p : ℝ × ℝ => |f p - h p| * spinV1 a p.1 * spinV1 a p.2) := by
    refine (hfg.add hgh).mono' ?_ (Eventually.of_forall fun p => ?_)
    · have hV : Continuous (spinV1 a) := by unfold spinV1; fun_prop
      exact ((hfh_m.norm.mul (hV.comp continuous_fst).aestronglyMeasurable).mul
        (hV.comp continuous_snd).aestronglyMeasurable)
    · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (spinV1_nonneg ha p.1))
        (spinV1_nonneg ha p.2))]
      exact hpt p
  refine ⟨hfh_int, ?_⟩
  calc spinM2 a (fun p => f p - h p)
      ≤ ∫ p : ℝ × ℝ, (|f p - g p| * spinV1 a p.1 * spinV1 a p.2 +
          |g p - h p| * spinV1 a p.1 * spinV1 a p.2) :=
        integral_mono hfh_int (hfg.add hgh) hpt
    _ = spinM2 a (fun p => f p - g p) + spinM2 a (fun p => g p - h p) :=
        integral_add hfg hgh

/-! ### Section 2: `M_2`-convergent odd Laguerre expansion of `spinThermalXSym` -/

/-- Pointwise bound on `spinOddLaguerreBasis m n` from `abs_lagPsi_le` at `w = 1/2`. -/
lemma abs_spinOddLaguerreBasis_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (m n : ℕ) (p : ℝ × ℝ) :
    |spinOddLaguerreBasis m n p| ≤
      (1 - θ)⁻¹ * θ⁻¹ ^ (m + n) *
        Real.exp (-π * ((1 - θ) / (1 + θ)) * p.1 ^ 2) *
        Real.exp (-π * ((1 - θ) / (1 + θ)) * p.2 ^ 2) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hrpow_mul : (1 - θ) ^ (-(1 / 2 : ℝ)) * (1 - θ) ^ (-(1 / 2 : ℝ)) = (1 - θ)⁻¹ := by
    rw [← Real.rpow_add h1θ]; norm_num; exact Real.rpow_neg_one (1 - θ)
  have hterm : ∀ (a b : ℕ) (x y : ℝ),
      |lagPsi (1 / 2) a (x ^ 2 / 2) * lagPsi (1 / 2) b (y ^ 2 / 2)| ≤
        (1 - θ)⁻¹ * θ⁻¹ ^ (a + b) *
          Real.exp (-π * ((1 - θ) / (1 + θ)) * x ^ 2) *
          Real.exp (-π * ((1 - θ) / (1 + θ)) * y ^ 2) := by
    intro a b x y
    have ha := abs_lagPsi_le (w := 1 / 2) (by norm_num) hθ0 hθ1 (by positivity : 0 ≤ x ^ 2 / 2) a
    have hb := abs_lagPsi_le (w := 1 / 2) (by norm_num) hθ0 hθ1 (by positivity : 0 ≤ y ^ 2 / 2) b
    have hax : -2 * π * ((1 - θ) / (1 + θ)) * (x ^ 2 / 2) = -π * ((1 - θ) / (1 + θ)) * x ^ 2 := by ring
    have hby : -2 * π * ((1 - θ) / (1 + θ)) * (y ^ 2 / 2) = -π * ((1 - θ) / (1 + θ)) * y ^ 2 := by ring
    rw [hax] at ha; rw [hby] at hb
    rw [abs_mul]
    calc |lagPsi (1 / 2) a (x ^ 2 / 2)| * |lagPsi (1 / 2) b (y ^ 2 / 2)|
        ≤ ((1 - θ) ^ (-(1 / 2 : ℝ)) * θ⁻¹ ^ a * Real.exp (-π * ((1 - θ) / (1 + θ)) * x ^ 2)) *
          ((1 - θ) ^ (-(1 / 2 : ℝ)) * θ⁻¹ ^ b * Real.exp (-π * ((1 - θ) / (1 + θ)) * y ^ 2)) :=
          mul_le_mul ha hb (abs_nonneg _) (by positivity)
      _ = ((1 - θ) ^ (-(1 / 2 : ℝ)) * (1 - θ) ^ (-(1 / 2 : ℝ))) *
            (θ⁻¹ ^ a * θ⁻¹ ^ b) *
            Real.exp (-π * ((1 - θ) / (1 + θ)) * x ^ 2) *
            Real.exp (-π * ((1 - θ) / (1 + θ)) * y ^ 2) := by ring
      _ = (1 - θ)⁻¹ * θ⁻¹ ^ (a + b) *
            Real.exp (-π * ((1 - θ) / (1 + θ)) * x ^ 2) *
            Real.exp (-π * ((1 - θ) / (1 + θ)) * y ^ 2) := by rw [hrpow_mul, ← pow_add]
  unfold spinOddLaguerreBasis
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 := hterm m n p.1 p.2
  have h2 := hterm m n p.2 p.1
  have htri := abs_add_le (lagPsi (1 / 2) m (p.1 ^ 2 / 2) * lagPsi (1 / 2) n (p.2 ^ 2 / 2))
    (lagPsi (1 / 2) m (p.2 ^ 2 / 2) * lagPsi (1 / 2) n (p.1 ^ 2 / 2))
  have hcomm : (1 - θ)⁻¹ * θ⁻¹ ^ (m + n) *
      Real.exp (-π * ((1 - θ) / (1 + θ)) * p.2 ^ 2) *
      Real.exp (-π * ((1 - θ) / (1 + θ)) * p.1 ^ 2) =
      (1 - θ)⁻¹ * θ⁻¹ ^ (m + n) *
      Real.exp (-π * ((1 - θ) / (1 + θ)) * p.1 ^ 2) *
      Real.exp (-π * ((1 - θ) / (1 + θ)) * p.2 ^ 2) := by ring
  linarith

/-- Every symmetrised 2D thermal difference `spinThermalXSym βL βR` (`βL, βR > 0`) can be
approximated arbitrarily closely in `M_2` by elements of `spinOddLagSpan` (`spinnotes:L0a`(2), Step II.5). -/
lemma exists_oddLag_approx_thermalXSym {a βL βR : ℝ} (ha : 2 ≤ a) (hβL : 0 < βL) (hβR : 0 < βR)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Ψ ∈ spinOddLagSpan,
      Continuous Ψ ∧
      Integrable (fun p : ℝ × ℝ => |spinThermalXSym βL βR p - Ψ p| * spinV1 a p.1 * spinV1 a p.2) ∧
      spinM2 a (fun p => spinThermalXSym βL βR p - Ψ p) < ε := by
  set ϖL : ℝ := (βL - 1) / (βL + 1)
  set ϖR : ℝ := (βR - 1) / (βR + 1)
  have hϖL : |ϖL| < 1 := by
    rw [abs_lt]; constructor
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)]; linarith
  have hϖR : |ϖR| < 1 := by
    rw [abs_lt]; constructor
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)]; linarith
  have h1L : 0 < 1 - ϖL := by linarith [(abs_lt.mp hϖL).2]
  have h1R : 0 < 1 - ϖR := by linarith [(abs_lt.mp hϖR).2]
  have hβL_eq : βL = (1 + ϖL) / (1 - ϖL) := by
    dsimp only [ϖL]; field_simp [show βL + 1 ≠ 0 by linarith]; ring
  have hβR_eq : βR = (1 + ϖR) / (1 - ϖR) := by
    dsimp only [ϖR]; field_simp [show βR + 1 ≠ 0 by linarith]; ring
  set θ : ℝ := (1 + max |ϖL| |ϖR|) / 2
  have hθ0 : 0 < θ := by
    have : 0 ≤ max |ϖL| |ϖR| := le_trans (abs_nonneg ϖL) (le_max_left _ _)
    dsimp only [θ]; linarith
  have hθ1 : θ < 1 := by
    have : max |ϖL| |ϖR| < 1 := max_lt hϖL hϖR
    dsimp only [θ]; linarith
  have hϖL_lt_θ : |ϖL| < θ := by
    have : |ϖL| ≤ max |ϖL| |ϖR| := le_max_left _ _
    have : max |ϖL| |ϖR| < 1 := max_lt hϖL hϖR
    dsimp only [θ]; linarith
  have hϖR_lt_θ : |ϖR| < θ := by
    have : |ϖR| ≤ max |ϖL| |ϖR| := le_max_right _ _
    have : max |ϖL| |ϖR| < 1 := max_lt hϖL hϖR
    dsimp only [θ]; linarith
  set C : ℝ := 2 * (1 - ϖL) ^ (1 / 2 : ℝ) * (1 - ϖR) ^ (1 / 2 : ℝ)
  have hC_pos : 0 < C := by positivity
  let term : ℕ × ℕ → ℝ × ℝ → ℝ := fun mn p =>
    if Odd (mn.1 + mn.2) then
      C * (ϖL ^ mn.1 * ϖR ^ mn.2) * spinOddLaguerreBasis mn.1 mn.2 p
    else 0
  -- Pointwise `HasSum` for `spinThermalXSym βL βR p`
  have hhas : ∀ p : ℝ × ℝ, HasSum (fun mn : ℕ × ℕ => term mn p) (spinThermalXSym βL βR p) := by
    intro p
    have hLR := (spin_tensor_cayley_hasSum hϖL hϖR hβL_eq hβR_eq (p.1 ^ 2 / 2) (p.2 ^ 2 / 2)).mul_left C
    have hRL := (spin_tensor_cayley_hasSum hϖR hϖL hβR_eq hβL_eq (p.1 ^ 2 / 2) (p.2 ^ 2 / 2)).mul_left C
    have hRL_sw : HasSum (fun mn : ℕ × ℕ =>
        C * (if Odd (mn.1 + mn.2) then
          ϖL ^ mn.1 * ϖR ^ mn.2 * (lagPsi (1 / 2) mn.1 (p.2 ^ 2 / 2) * lagPsi (1 / 2) mn.2 (p.1 ^ 2 / 2))
        else 0))
        (C * (spinThermalX βR βL (p.1 ^ 2 / 2) (p.2 ^ 2 / 2) /
          (2 * (1 - ϖR) ^ (1 / 2 : ℝ) * (1 - ϖL) ^ (1 / 2 : ℝ)))) := by
      have hcomp := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hRL
      refine hcomp.congr_fun fun mn => ?_
      dsimp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap]
      by_cases h1 : Odd (mn.1 + mn.2)
      · have h2 : Odd (mn.2 + mn.1) := by rwa [add_comm]
        simp only [h1, h2, ↓reduceIte]; ring
      · have h2 : ¬Odd (mn.2 + mn.1) := by rwa [add_comm]
        simp only [h1, h2, ↓reduceIte]
    have havg := (hLR.add hRL_sw).mul_left (1 / 2 : ℝ)
    convert havg using 1
    · ext mn
      dsimp only [term]
      split_ifs with hodd
      · unfold spinOddLaguerreBasis; ring
      · ring
    · unfold spinThermalXSym
      have h1 : C * (spinThermalX βL βR (p.1 ^ 2 / 2) (p.2 ^ 2 / 2) /
          (2 * (1 - ϖL) ^ (1 / 2 : ℝ) * (1 - ϖR) ^ (1 / 2 : ℝ))) =
          spinThermalX βL βR (p.1 ^ 2 / 2) (p.2 ^ 2 / 2) := by
        dsimp only [C]; field_simp [hC_pos.ne']
      have h2 : C * (spinThermalX βR βL (p.1 ^ 2 / 2) (p.2 ^ 2 / 2) /
          (2 * (1 - ϖR) ^ (1 / 2 : ℝ) * (1 - ϖL) ^ (1 / 2 : ℝ))) =
          spinThermalX βR βL (p.1 ^ 2 / 2) (p.2 ^ 2 / 2) := by
        dsimp only [C]; field_simp [hC_pos.ne']
      rw [h1, h2]
  -- Finite truncations `S K` lie in `spinOddLagSpan` and are continuous
  let S : ℕ → ℝ × ℝ → ℝ := fun K p => ∑ mn ∈ Finset.range K ×ˢ Finset.range K, term mn p
  have hS_mem : ∀ K : ℕ, S K ∈ spinOddLagSpan := by
    intro K
    have heq : S K = ∑ mn ∈ Finset.range K ×ˢ Finset.range K, term mn := by
      ext p; simp [S, Finset.sum_apply]
    rw [heq]
    refine Submodule.sum_mem _ fun mn _ => ?_
    dsimp only [term]
    split_ifs with hodd
    · have hsm : (fun p => C * (ϖL ^ mn.1 * ϖR ^ mn.2) * spinOddLaguerreBasis mn.1 mn.2 p) =
          (C * (ϖL ^ mn.1 * ϖR ^ mn.2)) • spinOddLaguerreBasis mn.1 mn.2 := rfl
      rw [hsm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨mn.1, mn.2, hodd, rfl⟩)
    · exact Submodule.zero_mem _
  have hS_cont : ∀ K : ℕ, Continuous (S K) := by
    intro K
    have hterm_cont : ∀ mn : ℕ × ℕ, Continuous (term mn) := fun mn => by
      dsimp only [term]
      split_ifs
      · have hpsi : ∀ k, Continuous (fun t : ℝ => lagPsi (1 / 2) k t) := fun k => by
          unfold lagPsi lagL; fun_prop
        have hbas : Continuous (spinOddLaguerreBasis mn.1 mn.2) := by
          unfold spinOddLaguerreBasis
          exact continuous_const.mul
            (((hpsi mn.1).comp ((continuous_fst.pow 2).div_const 2)).mul
              ((hpsi mn.2).comp ((continuous_snd.pow 2).div_const 2)) |>.add
             (((hpsi mn.1).comp ((continuous_snd.pow 2).div_const 2)).mul
              ((hpsi mn.2).comp ((continuous_fst.pow 2).div_const 2))))
        exact continuous_const.mul hbas
      · exact continuous_zero
    unfold S; fun_prop
  -- Cofinal convergence `S K p → spinThermalXSym βL βR p`
  have hcofinal : Tendsto (fun K : ℕ => Finset.range K ×ˢ Finset.range K) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup (fun mn => max mn.1 mn.2) + 1, fun K hK mn hmn => ?_⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have hle : max mn.1 mn.2 ≤ s.sup (fun mn => max mn.1 mn.2) :=
      Finset.le_sup (f := fun mn : ℕ × ℕ => max mn.1 mn.2) hmn
    exact ⟨lt_of_le_of_lt ((le_max_left _ _).trans hle) (by omega),
           lt_of_le_of_lt ((le_max_right _ _).trans hle) (by omega)⟩
  have hS_tend : ∀ p : ℝ × ℝ, Tendsto (fun K => S K p) atTop (𝓝 (spinThermalXSym βL βR p)) :=
    fun p => (hhas p).comp hcofinal
  -- Uniform Gaussian domination of `|S K p|` and `|spinThermalXSym βL βR p|`
  set qL : ℝ := |ϖL| / θ
  set qR : ℝ := |ϖR| / θ
  have hqL0 : 0 ≤ qL := div_nonneg (abs_nonneg _) hθ0.le
  have hqR0 : 0 ≤ qR := div_nonneg (abs_nonneg _) hθ0.le
  have hqL1 : qL < 1 := (div_lt_one hθ0).mpr hϖL_lt_θ
  have hqR1 : qR < 1 := (div_lt_one hθ0).mpr hϖR_lt_θ
  set D : ℝ := C * (1 - θ)⁻¹ * (1 - qL)⁻¹ * (1 - qR)⁻¹
  have hD_nn : 0 ≤ D := by
    have : 0 < 1 - θ := sub_pos.mpr hθ1
    have : 0 < 1 - qL := sub_pos.mpr hqL1
    have : 0 < 1 - qR := sub_pos.mpr hqR1
    positivity
  set sθ : ℝ := (1 - θ) / (1 + θ)
  have hsθ_pos : 0 < sθ := div_pos (sub_pos.mpr hθ1) (by linarith)
  have hS_bd : ∀ K p, |S K p| ≤ D * Real.exp (-π * sθ * p.1 ^ 2) * Real.exp (-π * sθ * p.2 ^ 2) := by
    intro K p
    have hterm_bd : ∀ mn : ℕ × ℕ,
        |term mn p| ≤ C * (1 - θ)⁻¹ * (qL ^ mn.1 * qR ^ mn.2) *
          Real.exp (-π * sθ * p.1 ^ 2) * Real.exp (-π * sθ * p.2 ^ 2) := by
      intro mn
      dsimp only [term]
      split_ifs
      · rw [abs_mul, abs_mul, abs_of_pos hC_pos, abs_mul, abs_pow, abs_pow]
        have hb := abs_spinOddLaguerreBasis_le hθ0 hθ1 mn.1 mn.2 p
        have hqpow : |ϖL| ^ mn.1 * |ϖR| ^ mn.2 * θ⁻¹ ^ (mn.1 + mn.2) = qL ^ mn.1 * qR ^ mn.2 := by
          rw [pow_add]
          dsimp only [qL, qR]
          rw [div_eq_mul_inv |ϖL| θ, div_eq_mul_inv |ϖR| θ, mul_pow, mul_pow]
          ring
        calc C * (|ϖL| ^ mn.1 * |ϖR| ^ mn.2) * |spinOddLaguerreBasis mn.1 mn.2 p|
            ≤ C * (|ϖL| ^ mn.1 * |ϖR| ^ mn.2) *
                ((1 - θ)⁻¹ * θ⁻¹ ^ (mn.1 + mn.2) *
                  Real.exp (-π * sθ * p.1 ^ 2) * Real.exp (-π * sθ * p.2 ^ 2)) :=
              mul_le_mul_of_nonneg_left hb (by positivity)
          _ = C * (1 - θ)⁻¹ * (|ϖL| ^ mn.1 * |ϖR| ^ mn.2 * θ⁻¹ ^ (mn.1 + mn.2)) *
                Real.exp (-π * sθ * p.1 ^ 2) * Real.exp (-π * sθ * p.2 ^ 2) := by ring
          _ = C * (1 - θ)⁻¹ * (qL ^ mn.1 * qR ^ mn.2) *
                Real.exp (-π * sθ * p.1 ^ 2) * Real.exp (-π * sθ * p.2 ^ 2) := by rw [hqpow]
      · rw [abs_zero]
        have : 0 < 1 - θ := sub_pos.mpr hθ1
        positivity
    have hgeom : ∀ {q : ℝ}, 0 ≤ q → q < 1 →
        (∑ k ∈ Finset.range K, q ^ k) ≤ (1 - q)⁻¹ := fun {q} hq0 hq1 => by
      have hsum := geom_sum_eq (ne_of_lt hq1) K
      rw [hsum]
      have h1q : 0 < 1 - q := sub_pos.mpr hq1
      rw [div_eq_mul_inv, show (q ^ K - 1) * (q - 1)⁻¹ = (1 - q ^ K) * (1 - q)⁻¹ by
        have : q - 1 = -(1 - q) := by ring
        rw [this, inv_neg]; ring]
      exact mul_le_of_le_one_left (inv_nonneg.mpr h1q.le) (sub_le_self 1 (pow_nonneg hq0 K))
    calc |S K p|
        ≤ ∑ mn ∈ Finset.range K ×ˢ Finset.range K, |term mn p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ mn ∈ Finset.range K ×ˢ Finset.range K,
            (C * (1 - θ)⁻¹ * Real.exp (-π * sθ * p.1 ^ 2) * Real.exp (-π * sθ * p.2 ^ 2)) *
              (qL ^ mn.1 * qR ^ mn.2) := by
          refine Finset.sum_le_sum fun mn _ => (hterm_bd mn).trans_eq (by ring)
      _ = (C * (1 - θ)⁻¹ * Real.exp (-π * sθ * p.1 ^ 2) * Real.exp (-π * sθ * p.2 ^ 2)) *
            ((∑ m ∈ Finset.range K, qL ^ m) * (∑ n ∈ Finset.range K, qR ^ n)) := by
          rw [← Finset.mul_sum, Finset.sum_product, Finset.sum_mul_sum]
      _ ≤ (C * (1 - θ)⁻¹ * Real.exp (-π * sθ * p.1 ^ 2) * Real.exp (-π * sθ * p.2 ^ 2)) *
            ((1 - qL)⁻¹ * (1 - qR)⁻¹) := by
          have h1 := hgeom hqL0 hqL1
          have h2 := hgeom hqR0 hqR1
          have hnn1 : 0 ≤ ∑ m ∈ Finset.range K, qL ^ m := Finset.sum_nonneg fun _ _ => pow_nonneg hqL0 _
          have hnn2 : 0 ≤ ∑ n ∈ Finset.range K, qR ^ n := Finset.sum_nonneg fun _ _ => pow_nonneg hqR0 _
          have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
          have hmul := mul_le_mul h1 h2 hnn2 (inv_nonneg.mpr (sub_pos.mpr hqL1).le)
          exact mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = D * Real.exp (-π * sθ * p.1 ^ 2) * Real.exp (-π * sθ * p.2 ^ 2) := by dsimp only [D]; ring
  have hX_bd : ∀ p, |spinThermalXSym βL βR p| ≤
      D * Real.exp (-π * sθ * p.1 ^ 2) * Real.exp (-π * sθ * p.2 ^ 2) := fun p =>
    le_of_tendsto (hS_tend p).abs (Eventually.of_forall fun K => hS_bd K p)
  -- Dominated convergence in `M_2` as `K → ∞`
  have h1D_int : Integrable (fun x : ℝ => Real.exp (-π * sθ * x ^ 2) * spinV1 a x) := by
    refine (spinIntegrable_exp_neg_quad_linear (c := 2 * π * Real.sqrt a)
      (by positivity : 0 < π * sθ)).mono' ?_ (Eventually.of_forall fun x => ?_)
    · have hV : Continuous (spinV1 a) := by unfold spinV1; fun_prop
      exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).mul hV).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (spinV1_nonneg ha x))]
      calc Real.exp (-π * sθ * x ^ 2) * spinV1 a x
          ≤ Real.exp (-π * sθ * x ^ 2) * Real.exp (2 * π * Real.sqrt a * |x|) :=
            mul_le_mul_of_nonneg_left (spinV1_le_exp ha x) (Real.exp_pos _).le
        _ = Real.exp (-(π * sθ) * x ^ 2 + 2 * π * Real.sqrt a * |x|) := by
            rw [← Real.exp_add]; congr 1; ring
  have hdom : Integrable (fun p : ℝ × ℝ =>
      (2 * D) * ((Real.exp (-π * sθ * p.1 ^ 2) * spinV1 a p.1) *
        (Real.exp (-π * sθ * p.2 ^ 2) * spinV1 a p.2))) := by
    rw [Measure.volume_eq_prod]
    exact (h1D_int.mul_prod h1D_int).const_mul _
  have hX_cont : Continuous (spinThermalXSym βL βR) := by
    unfold spinThermalXSym spinThermalX; fun_prop
  have hdiff_bound : ∀ K p,
      ‖|spinThermalXSym βL βR p - S K p| * spinV1 a p.1 * spinV1 a p.2‖ ≤
        (2 * D) * ((Real.exp (-π * sθ * p.1 ^ 2) * spinV1 a p.1) *
          (Real.exp (-π * sθ * p.2 ^ 2) * spinV1 a p.2)) := by
    intro K p
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (spinV1_nonneg ha p.1))
      (spinV1_nonneg ha p.2))]
    have htri : |spinThermalXSym βL βR p - S K p| ≤
        2 * D * Real.exp (-π * sθ * p.1 ^ 2) * Real.exp (-π * sθ * p.2 ^ 2) := by
      have h1 := hX_bd p
      have h2 := hS_bd K p
      have h3 := abs_sub (spinThermalXSym βL βR p) (S K p)
      linarith
    have hv1 := spinV1_nonneg ha p.1
    have hv2 := spinV1_nonneg ha p.2
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htri hv1) hv2
    exact hmul.trans_eq (by ring)
  have htend_M2 : Tendsto (fun K => spinM2 a (fun p => spinThermalXSym βL βR p - S K p)) atTop (𝓝 0) := by
    have hzero : (∫ _p : ℝ × ℝ, (0 : ℝ)) = 0 := integral_zero _ _
    rw [← hzero]
    refine tendsto_integral_of_dominated_convergence _ ?_ hdom ?_ ?_
    · intro K
      have hV : Continuous (spinV1 a) := by unfold spinV1; fun_prop
      exact (((continuous_abs.comp (hX_cont.sub (hS_cont K))).mul
        (hV.comp continuous_fst)).mul (hV.comp continuous_snd)).aestronglyMeasurable
    · intro K; exact Eventually.of_forall (hdiff_bound K)
    · refine Eventually.of_forall fun p => ?_
      have h1 : Tendsto (fun K => |spinThermalXSym βL βR p - S K p|) atTop
          (𝓝 |spinThermalXSym βL βR p - spinThermalXSym βL βR p|) :=
        (tendsto_const_nhds.sub (hS_tend p)).abs
      simpa [sub_self, abs_zero] using (h1.mul_const (spinV1 a p.1)).mul_const (spinV1 a p.2)
  obtain ⟨K, hK⟩ := (htend_M2.eventually (gt_mem_nhds hε)).exists
  have hV : Continuous (spinV1 a) := by unfold spinV1; fun_prop
  have hint_K : Integrable (fun p : ℝ × ℝ =>
      |spinThermalXSym βL βR p - S K p| * spinV1 a p.1 * spinV1 a p.2) :=
    hdom.mono'
      ((((continuous_abs.comp (hX_cont.sub (hS_cont K))).mul
        (hV.comp continuous_fst)).mul (hV.comp continuous_snd)).aestronglyMeasurable)
      (Eventually.of_forall (hdiff_bound K))
  exact ⟨S K, hS_mem K, hS_cont K, hint_K, hK⟩

/-- Every element of `spinThermalXSymSpan` is continuous, and for `r ∈ [0, 1)` its Mehler
integrand is integrable and `spinMehlerOp r` maps `spinThermalXSymSpan` into itself. -/
lemma spinThermalXSymSpan_props {g : ℝ × ℝ → ℝ} (hg : g ∈ spinThermalXSymSpan) :
    Continuous g ∧
    ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      (∀ p : ℝ × ℝ, Integrable (fun q : ℝ × ℝ =>
        spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 * g q)) ∧
      spinMehlerOp r g ∈ spinThermalXSymSpan := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨βL, βR, hβL, hβR, rfl⟩
    refine ⟨by unfold spinThermalXSym spinThermalX; fun_prop, fun {r} hr0 hr1 => ⟨fun p => ?_, ?_⟩⟩
    · have hA1 := (spinMehlerOp_gaussian2D hr0 hr1 hβL hβR p).1
      have hA2 := (spinMehlerOp_gaussian2D hr0 hr1 (inv_pos.mpr hβL) (inv_pos.mpr hβR) p).1
      have hB1 := (spinMehlerOp_gaussian2D hr0 hr1 hβR hβL p).1
      have hB2 := (spinMehlerOp_gaussian2D hr0 hr1 (inv_pos.mpr hβR) (inv_pos.mpr hβL) p).1
      have hLR : Integrable (fun q : ℝ × ℝ => spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 *
          spinThermalX βL βR (q.1 ^ 2 / 2) (q.2 ^ 2 / 2)) := by
        refine (hA1.sub (hA2.const_mul ((βL * βR) ^ (-(1 / 2 : ℝ))))).congr (Eventually.of_forall fun q => ?_)
        dsimp [Pi.sub_apply]; unfold spinThermalX; simp only [div_eq_mul_inv]; ring_nf
      have hRL : Integrable (fun q : ℝ × ℝ => spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 *
          spinThermalX βR βL (q.1 ^ 2 / 2) (q.2 ^ 2 / 2)) := by
        refine (hB1.sub (hB2.const_mul ((βR * βL) ^ (-(1 / 2 : ℝ))))).congr (Eventually.of_forall fun q => ?_)
        dsimp [Pi.sub_apply]; unfold spinThermalX; simp only [div_eq_mul_inv]; ring_nf
      refine ((hLR.add hRL).const_mul (1 / 2 : ℝ)).congr (Eventually.of_forall fun q => ?_)
      dsimp [Pi.add_apply]; unfold spinThermalXSym; ring
    · have heq : spinMehlerOp r (spinThermalXSym βL βR) =
          (mehlerKappa r βL * mehlerKappa r βR) •
            spinThermalXSym (mehlerBeta r βL) (mehlerBeta r βR) :=
        funext (spinMehlerOp_thermalXSym hr0 hr1 hβL hβR)
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨mehlerBeta r βL, mehlerBeta r βR, mehlerBeta_pos hr0 hr1 hβL, mehlerBeta_pos hr0 hr1 hβR, rfl⟩)
  · refine ⟨continuous_zero, fun {r} _ _ => ⟨fun p => by simp, ?_⟩⟩
    have h0 : spinMehlerOp r (0 : ℝ × ℝ → ℝ) = 0 := by ext p; unfold spinMehlerOp; simp
    rw [h0]; exact Submodule.zero_mem _
  · intro f g _ _ ⟨hf_c, hf_m⟩ ⟨hg_c, hg_m⟩
    refine ⟨hf_c.add hg_c, fun {r} hr0 hr1 => ⟨fun p => ?_, ?_⟩⟩
    · have h1 := (hf_m hr0 hr1).1 p
      have h2 := (hg_m hr0 hr1).1 p
      refine (h1.add h2).congr (Eventually.of_forall fun q => ?_)
      simp only [Pi.add_apply]; ring
    · have hadd : spinMehlerOp r (f + g) = spinMehlerOp r f + spinMehlerOp r g := by
        ext p; unfold spinMehlerOp
        have h1 := (hf_m hr0 hr1).1 p
        have h2 := (hg_m hr0 hr1).1 p
        have hsplit : (fun q : ℝ × ℝ => spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 *
            (f + g) q) = fun q =>
            spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 * f q +
            spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 * g q := by
          ext q; simp only [Pi.add_apply]; ring
        rw [hsplit, integral_add h1 h2]; rfl
      rw [hadd]; exact Submodule.add_mem _ (hf_m hr0 hr1).2 (hg_m hr0 hr1).2
  · intro c f _ ⟨hf_c, hf_m⟩
    refine ⟨hf_c.const_smul c, fun {r} hr0 hr1 => ⟨fun p => ?_, ?_⟩⟩
    · have h1 := (hf_m hr0 hr1).1 p
      refine (h1.const_mul c).congr (Eventually.of_forall fun q => ?_)
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    · have hsm : spinMehlerOp r (c • f) = c • spinMehlerOp r f := by
        ext p; unfold spinMehlerOp
        have hsplit : (fun q : ℝ × ℝ => spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 *
            (c • f) q) = fun q =>
            c * (spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 * f q) := by
          ext q; simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [hsplit, integral_const_mul]; rfl
      rw [hsm]; exact Submodule.smul_mem _ c (hf_m hr0 hr1).2

/-- Every element of `spinThermalXSymSpan` can be approximated arbitrarily closely in `M_2`
by elements of `spinOddLagSpan`. -/
lemma exists_oddLag_approx_thermalXSymSpan {a : ℝ} (ha : 2 ≤ a)
    {g : ℝ × ℝ → ℝ} (hg : g ∈ spinThermalXSymSpan) :
    ∀ {ε : ℝ}, 0 < ε → ∃ Ψ ∈ spinOddLagSpan,
      Continuous Ψ ∧
      Integrable (fun p : ℝ × ℝ => |g p - Ψ p| * spinV1 a p.1 * spinV1 a p.2) ∧
      spinM2 a (fun p => g p - Ψ p) < ε := by
  refine Submodule.span_induction
    (p := fun g _ => ∀ {ε : ℝ}, 0 < ε → ∃ Ψ ∈ spinOddLagSpan,
      Continuous Ψ ∧
      Integrable (fun p : ℝ × ℝ => |g p - Ψ p| * spinV1 a p.1 * spinV1 a p.2) ∧
      spinM2 a (fun p => g p - Ψ p) < ε) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨βL, βR, hβL, hβR, rfl⟩ ε hε
    exact exists_oddLag_approx_thermalXSym ha hβL hβR hε
  · intro ε hε
    refine ⟨0, Submodule.zero_mem _, continuous_zero, by simp, ?_⟩
    unfold spinM2; simpa using hε
  · intro f g hf_s hg_s hf hg ε hε
    obtain ⟨Ψ₁, hΨ₁_mem, hΨ₁_c, hΨ₁_int, hΨ₁_lt⟩ := hf (by linarith : 0 < ε / 2)
    obtain ⟨Ψ₂, hΨ₂_mem, hΨ₂_c, hΨ₂_int, hΨ₂_lt⟩ := hg (by linarith : 0 < ε / 2)
    have hf_c := (spinThermalXSymSpan_props hf_s).1
    have hg_c := (spinThermalXSymSpan_props hg_s).1
    refine ⟨Ψ₁ + Ψ₂, Submodule.add_mem _ hΨ₁_mem hΨ₂_mem, hΨ₁_c.add hΨ₂_c, ?_⟩
    have hpt : ∀ p : ℝ × ℝ,
        |(f + g) p - (Ψ₁ + Ψ₂) p| * spinV1 a p.1 * spinV1 a p.2 ≤
          |f p - Ψ₁ p| * spinV1 a p.1 * spinV1 a p.2 +
          |g p - Ψ₂ p| * spinV1 a p.1 * spinV1 a p.2 := by
      intro p
      simp only [Pi.add_apply]
      have htri : |f p + g p - (Ψ₁ p + Ψ₂ p)| ≤ |f p - Ψ₁ p| + |g p - Ψ₂ p| := by
        have : f p + g p - (Ψ₁ p + Ψ₂ p) = (f p - Ψ₁ p) + (g p - Ψ₂ p) := by ring
        rw [this]; exact abs_add_le _ _
      have hv1 := spinV1_nonneg ha p.1
      have hv2 := spinV1_nonneg ha p.2
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htri hv1) hv2
      linarith
    have hint : Integrable (fun p : ℝ × ℝ =>
        |(f + g) p - (Ψ₁ + Ψ₂) p| * spinV1 a p.1 * spinV1 a p.2) := by
      refine (hΨ₁_int.add hΨ₂_int).mono' ?_ (Eventually.of_forall fun p => ?_)
      · have hV : Continuous (spinV1 a) := by unfold spinV1; fun_prop
        exact (((continuous_abs.comp ((hf_c.add hg_c).sub (hΨ₁_c.add hΨ₂_c))).mul
          (hV.comp continuous_fst)).mul (hV.comp continuous_snd)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (spinV1_nonneg ha p.1))
          (spinV1_nonneg ha p.2))]
        exact hpt p
    refine ⟨hint, ?_⟩
    calc spinM2 a (fun p => (f + g) p - (Ψ₁ + Ψ₂) p)
        ≤ ∫ p : ℝ × ℝ, (|f p - Ψ₁ p| * spinV1 a p.1 * spinV1 a p.2 +
            |g p - Ψ₂ p| * spinV1 a p.1 * spinV1 a p.2) :=
          integral_mono hint (hΨ₁_int.add hΨ₂_int) hpt
      _ = spinM2 a (fun p => f p - Ψ₁ p) + spinM2 a (fun p => g p - Ψ₂ p) :=
          integral_add hΨ₁_int hΨ₂_int
      _ < ε := by linarith
  · intro c f _ hf ε hε
    by_cases hc : c = 0
    · refine ⟨0, Submodule.zero_mem _, continuous_zero, by simp [hc], ?_⟩
      unfold spinM2; simpa [hc] using hε
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      obtain ⟨Ψ, hΨ_mem, hΨ_c, hΨ_int, hΨ_lt⟩ := hf (by positivity : 0 < ε / |c|)
      refine ⟨c • Ψ, Submodule.smul_mem _ c hΨ_mem, hΨ_c.const_smul c, ?_, ?_⟩
      · have heq : (fun p : ℝ × ℝ => |(c • f) p - (c • Ψ) p| * spinV1 a p.1 * spinV1 a p.2) =
            fun p => |c| * (|f p - Ψ p| * spinV1 a p.1 * spinV1 a p.2) := by
          ext p; simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]; ring
        rw [heq]; exact hΨ_int.const_mul _
      · have heq : spinM2 a (fun p => (c • f) p - (c • Ψ) p) = |c| * spinM2 a (fun p => f p - Ψ p) := by
          unfold spinM2
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun p => ?_)
          simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]; ring
        rw [heq]
        calc |c| * spinM2 a (fun p => f p - Ψ p)
            < |c| * (ε / |c|) := mul_lt_mul_of_pos_left hΨ_lt hc_pos
          _ = ε := mul_div_cancel₀ ε hc_pos.ne'

/-! ### Section 3: Theorem B (`exists_oddLag_approx_mehler`) and Headline (`spinnotes:L0a`(2)) -/

/-- **Theorem B (`M_2`-approximation of `A_r Φ` by `\mathcal L_{\rm odd}`, Route 2B, `spinnotes:L0a`(2)):**
for every `a ≥ 2`, `r ∈ [0, 1)`, `Φ ∈ SpinTestClass a`, and `δ > 0`, there exists `Ψ ∈ spinOddLagSpan`
with `spinM2 a (fun p => spinMehlerOp r Φ p - Ψ p) < δ`. -/
theorem exists_oddLag_approx_mehler {a r : ℝ} (ha : 2 ≤ a) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Ψ ∈ spinOddLagSpan,
      Continuous Ψ ∧
      Integrable (fun p : ℝ × ℝ => |spinMehlerOp r Φ p - Ψ p| * spinV1 a p.1 * spinV1 a p.2) ∧
      spinM2 a (fun p => spinMehlerOp r Φ p - Ψ p) < δ := by
  obtain ⟨B, hB_pos, hB⟩ := spinM2_mehlerOp_le_L2 ha hr0 hr1
  obtain ⟨g₀, hg₀_mem, hg₀_cont, hΦg₀_sq, hΦg₀_lt⟩ :=
    exists_thermalXSym_approx_L2 ha hΦ (by positivity : 0 < δ / (2 * B))
  obtain ⟨_, hg₀_mehler⟩ := spinThermalXSymSpan_props hg₀_mem
  obtain ⟨hg₀_kern_int, hArg₀_mem⟩ := hg₀_mehler hr0 hr1
  obtain ⟨hArg₀_cont, _⟩ := spinThermalXSymSpan_props hArg₀_mem
  -- Linearity `A_r (Φ - g₀) = A_r Φ - A_r g₀`
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := spinTestClass_L1_le_M2 ha
  obtain ⟨hΦ_inf, _⟩ := hC₀ hΦ
  have hAr_sub : (fun p : ℝ × ℝ => spinMehlerOp r Φ p - spinMehlerOp r g₀ p) =
      spinMehlerOp r (fun q => Φ q - g₀ q) := by
    ext p
    unfold spinMehlerOp
    have hΦ_kern_int : Integrable (fun q : ℝ × ℝ =>
        spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2 * Φ q) := by
      have h1 := (integral_spinMehlerKernel1D_cosh hr0 hr1 (b := 0) le_rfl p.1).1
      have h2 := (integral_spinMehlerKernel1D_cosh hr0 hr1 (b := 0) le_rfl p.2).1
      simp only [Real.sqrt_zero, mul_zero, zero_mul, Real.cosh_zero, mul_one] at h1 h2
      have hK_int : Integrable (fun q : ℝ × ℝ =>
          spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2) := by
        rw [Measure.volume_eq_prod]; exact h1.mul_prod h2
      refine (hK_int.const_mul (C₀ * spinM2 a Φ)).mono' ?_ (Eventually.of_forall fun q => ?_)
      · have hK : Continuous (fun q : ℝ × ℝ =>
            spinMehlerKernel1D r p.1 q.1 * spinMehlerKernel1D r p.2 q.2) := by
          unfold spinMehlerKernel1D; fun_prop
        exact (hK.mul hΦ.cont).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (mul_nonneg (spinMehlerKernel1D_nonneg hr1 p.1 q.1)
              (spinMehlerKernel1D_nonneg hr1 p.2 q.2))]
        have := mul_le_mul_of_nonneg_left (hΦ_inf q)
          (mul_nonneg (spinMehlerKernel1D_nonneg hr1 p.1 q.1) (spinMehlerKernel1D_nonneg hr1 p.2 q.2))
        linarith
    rw [← integral_sub hΦ_kern_int (hg₀_kern_int p)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    ring
  -- Hilbert–Schmidt bound on `A_r Φ - A_r g₀`
  obtain ⟨hHS_int, hHS_le⟩ := hB (g := fun q => Φ q - g₀ q) (hΦ.cont.sub hg₀_cont).measurable hΦg₀_sq
  rw [← hAr_sub] at hHS_int hHS_le
  have hHS_lt : spinM2 a (fun p => spinMehlerOp r Φ p - spinMehlerOp r g₀ p) < δ / 2 := by
    calc spinM2 a (fun p => spinMehlerOp r Φ p - spinMehlerOp r g₀ p)
        ≤ B * Real.sqrt (∫ q : ℝ × ℝ, (Φ q - g₀ q) ^ 2) := hHS_le
      _ < B * (δ / (2 * B)) := mul_lt_mul_of_pos_left hΦg₀_lt hB_pos
      _ = δ / 2 := by field_simp [hB_pos.ne']
  -- Cayley approximation of `A_r g₀ ∈ spinThermalXSymSpan`
  obtain ⟨Ψ, hΨ_mem, hΨ_cont, hΨ_int, hΨ_lt⟩ :=
    exists_oddLag_approx_thermalXSymSpan ha hArg₀_mem (by linarith : 0 < δ / 2)
  have htri := spinM2_sub_le_add ha hHS_int hΨ_int
    ((spinMehlerOp_measurable hΦ.cont.measurable).sub hΨ_cont.measurable).aestronglyMeasurable
  exact ⟨Ψ, hΨ_mem, hΨ_cont, htri.1, by linarith [htri.2]⟩

/-- **Theorem L.0a(2) (`spinnotes:L0a`(2), headline):**
for every `a ≥ 2`, every `Φ ∈ SpinTestClass a`, and every `ε > 0`, there exists
`Ψ ∈ spinOddLagSpan` with `spinM2 a (Φ - Ψ) < ε`. -/
theorem spinZ_L0a_dense {a : ℝ} (ha : 2 ≤ a)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Ψ ∈ spinOddLagSpan, spinM2 a (Φ - Ψ) < ε := by
  have htend := tendsto_spinM2_mehler_sub ha hΦ
  have hIco : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ico (1 / 2 : ℝ) 1 :=
    Ico_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)
  have hev := hIco.and (htend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2)))
  obtain ⟨r, ⟨hr12, hr1⟩, hAr_lt⟩ := hev.exists
  have hr0 : 0 ≤ r := by linarith
  obtain ⟨Ψ, hΨ_mem, hΨ_cont, hΨ_int, hΨ_lt⟩ :=
    exists_oddLag_approx_mehler ha hr0 hr1 hΦ (by linarith : 0 < ε / 2)
  have hΦ_sub_Ar_int : Integrable (fun p : ℝ × ℝ =>
      |Φ p - spinMehlerOp r Φ p| * spinV1 a p.1 * spinV1 a p.2) := by
    have hAr_int := spinMehlerOp_M2_integrable ha hr0 hr1 hΦ
    refine (hΦ.int_M2.add hAr_int).mono' ?_ (Eventually.of_forall fun p => ?_)
    · have hV : Continuous (spinV1 a) := by unfold spinV1; fun_prop
      exact (((continuous_abs.measurable.comp
        (hΦ.cont.measurable.sub (spinMehlerOp_measurable hΦ.cont.measurable))).mul
        (hV.measurable.comp measurable_fst)).mul (hV.measurable.comp measurable_snd)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (spinV1_nonneg ha p.1))
        (spinV1_nonneg ha p.2))]
      dsimp only [Pi.add_apply]
      have htri := abs_sub (Φ p) (spinMehlerOp r Φ p)
      have hv1 := spinV1_nonneg ha p.1
      have hv2 := spinV1_nonneg ha p.2
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htri hv1) hv2
      linarith
  have hAr_symm : spinM2 a (fun p => Φ p - spinMehlerOp r Φ p) =
      spinM2 a (fun p => spinMehlerOp r Φ p - Φ p) := by
    unfold spinM2
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only; rw [abs_sub_comm]
  have htri := spinM2_sub_le_add ha hΦ_sub_Ar_int hΨ_int (hΦ.cont.sub hΨ_cont).aestronglyMeasurable
  refine ⟨Ψ, hΨ_mem, ?_⟩
  change spinM2 a (fun p => Φ p - Ψ p) < ε
  linarith [htri.2, hAr_symm]

/-- Corollary (`spinnotes:L0a`(2)): `SpinCertifiedClass a` is `M_2`-dense in `SpinTestClass a`. -/
theorem spinZ_L0a_dense_certified {a : ℝ} (ha : 2 ≤ a)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Ψ : ℝ × ℝ → ℝ, SpinCertifiedClass a Ψ ∧ spinM2 a (Φ - Ψ) < ε := by
  obtain ⟨Ψ, hΨ, hlt⟩ := spinZ_L0a_dense ha hΦ hε
  exact ⟨Ψ, spinOddLagSpan_subset_certified hΨ, hlt⟩

/-- info: 'FormalResearch.ModularBootstrap.Spin.exists_oddLag_approx_mehler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.exists_oddLag_approx_mehler

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinZ_L0a_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spinZ_L0a_dense

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinZ_L0a_dense_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spinZ_L0a_dense_certified

end FormalResearch.ModularBootstrap.Spin

