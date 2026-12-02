module

public import FormalResearch.ModularBootstrap.Spin.SpinContMeasure
public import FormalResearch.ModularBootstrap.Spin.SpinIntObstruction
public import FormalResearch.ModularBootstrap.Spin.SpinD3W
public import FormalResearch.ModularBootstrap.Spin.SpinS4Assembly
public import FormalResearch.ModularBootstrap.FiveTerm.UpperFiveTermVir
public import FormalResearch.ModularBootstrap.Duality.OptimalMeasure
public import FormalResearch.ModularBootstrap.Duality.ConstrainedThreshold
public import FormalResearch.ModularBootstrap.Constants

/-!
# INT-7 (`int:cont-spin`): constants, regime and the gap bounds

Helper lemmas for the assembly in `SpinContMain`: strict bounds for `ξ̄`, the eventual regime
`n/120 ≤ T(n) ≤ n/12` for `T(n) = ξ̄ n + A_opt n^{1/3} - K log n`, the gap bound obtained from an
integer-counting crossing measure through `int_obstr_b`, and the real-to-spinless upper bound
through `spinDSD` and the spinless five-term expansion.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Spin

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.Duality
open FormalResearch.ModularBootstrap.Integrality

/-- Strict bounds `1/120 < ξ̄ < 1/12`. -/
lemma xiBar_strict_bounds : (1 / 120 : ℝ) < xiBar ∧ xiBar < 1 / 12 := by
  have hpi0 : 0 < π := Real.pi_pos
  have hpi_lb : 3.14 < π := Real.pi_gt_d2
  have hpi_ub : π < 3.15 := Real.pi_lt_d2
  have hars : (1 / 2 : ℝ) ≤ Real.arsinh 1 := by
    rw [← Real.sinh_le_sinh, Real.sinh_arsinh, Real.sinh_eq]
    have he1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have hlt : Real.exp 1 ≤ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have he2 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      rw [Real.exp_neg, one_div]
      have he1' : Real.exp (2 : ℝ)⁻¹ ≤ 2 := by simpa [one_div] using he1
      exact inv_anti₀ (Real.exp_pos _) he1'
    linarith
  have hars_ub : Real.arsinh 1 ≤ Real.sqrt 2 := by
    rw [← Real.sinh_le_sinh, Real.sinh_arsinh, Real.sinh_eq]
    have hs2 : 1.4 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have he1 : 3.4 ≤ Real.exp (Real.sqrt 2) := by
      have hsum := Real.sum_le_exp_of_nonneg (Real.sqrt_nonneg 2) 3
      have h3 : (3.4 : ℝ) ≤ ∑ i ∈ Finset.range 3, (Real.sqrt 2) ^ i / i.factorial := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
        norm_num [Real.sq_sqrt zero_le_two]
        linarith
      exact h3.trans hsum
    have he2 : Real.exp (-Real.sqrt 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.sqrt_nonneg 2])
    linarith
  have hx : xiBar = Real.arsinh 1 ^ 2 / (3 * π ^ 2) := by
    unfold xiBar xiStar
    field_simp
  rw [hx]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith [hars, hpi_ub, hpi_lb]
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [hars_ub, hpi_lb, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-- The regime of `T(n) = ξ̄ n + A_opt n^{1/3} - K log n`: eventually `n/120 ≤ T(n) ≤ n/12`. -/
lemma spin_regime_eventually (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ n : ℝ in atTop,
      (1 / 120 : ℝ) * n ≤ xiBar * n + Aopt * n ^ ((1 : ℝ) / 3) - K * Real.log n ∧
      xiBar * n + Aopt * n ^ ((1 : ℝ) / 3) - K * Real.log n ≤ n / 12 := by
  obtain ⟨hlo, hhi⟩ := xiBar_strict_bounds
  set m : ℝ := min (xiBar - 1 / 120) (1 / 12 - xiBar) / 2 with hm
  have hm0 : 0 < m := by
    rw [hm]; have := lt_min (sub_pos.2 hlo) (sub_pos.2 hhi); linarith
  have hmε : m ≤ (xiBar - 1 / 120) / 2 := by
    rw [hm]; have := min_le_left (xiBar - 1 / 120) (1 / 12 - xiBar); linarith
  have hmδ : m ≤ (1 / 12 - xiBar) / 2 := by
    rw [hm]; have := min_le_right (xiBar - 1 / 120) (1 / 12 - xiBar); linarith
  -- logarithm is negligible against the identity
  have hlog : ∀ᶠ n : ℝ in atTop, K * Real.log n ≤ m * n := by
    have hc : 0 < m / (K + 1) := div_pos hm0 (by linarith)
    have hL := (Real.isLittleO_log_id_atTop.bound hc)
    filter_upwards [hL, eventually_ge_atTop (1 : ℝ)] with n hn hn1
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
    have hn_pos : 0 < n := by linarith
    have habs : ‖Real.log n‖ = Real.log n := Real.norm_of_nonneg hlogn
    have habs2 : ‖id n‖ = n := by simp [Real.norm_of_nonneg hn_pos.le]
    rw [habs, habs2] at hn
    have h1 : Real.log n ≤ m / (K + 1) * n := by simpa [id] using hn
    have h2 : K * Real.log n ≤ K * (m / (K + 1) * n) := mul_le_mul_of_nonneg_left h1 hK
    have h3 : K * (m / (K + 1) * n) ≤ m * n := by
      have hK1 : 0 < K + 1 := by linarith
      have : K * (m / (K + 1)) ≤ m := by
        rw [mul_div_assoc', div_le_iff₀ hK1]; nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this hn_pos.le]
    linarith
  -- the power n^{1/3} is negligible against the identity
  have hpow : ∀ᶠ n : ℝ in atTop, Aopt * n ^ ((1 : ℝ) / 3) ≤ m * n := by
    have hA : 0 < Aopt := FormalResearch.ModularBootstrap.FiveTerm.Aopt_pos
    have hc : 0 < m / Aopt := div_pos hm0 hA
    have ht := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 / 3 by norm_num)).eventually
      (gt_mem_nhds (show (0 : ℝ) < m / Aopt by positivity))
    filter_upwards [ht, eventually_gt_atTop (0 : ℝ)] with n hn hn0
    have hrel : n ^ ((1 : ℝ) / 3) = n * n ^ (-(2 / 3 : ℝ)) := by
      conv_lhs => rw [show (1 : ℝ) / 3 = 1 + -(2 / 3 : ℝ) by norm_num]
      rw [Real.rpow_add hn0, Real.rpow_one]
    have hle : n ^ (-(2 / 3 : ℝ)) ≤ m / Aopt := hn.le
    rw [hrel]
    have : Aopt * (n * n ^ (-(2 / 3 : ℝ))) = n * (Aopt * n ^ (-(2 / 3 : ℝ))) := by ring
    rw [this]
    have hAle : Aopt * n ^ (-(2 / 3 : ℝ)) ≤ m := by
      have := mul_le_mul_of_nonneg_left hle hA.le
      rwa [mul_div_cancel₀ _ hA.ne'] at this
    nlinarith [hAle, hn0]
  filter_upwards [hlog, hpow, eventually_ge_atTop (1 : ℝ)] with n hl hp hn1
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hpn : 0 ≤ Aopt * n ^ ((1 : ℝ) / 3) := by
    have := FormalResearch.ModularBootstrap.FiveTerm.Aopt_pos
    positivity
  constructor
  · nlinarith [hl, hp, hmε, hn1]
  · nlinarith [hl, hp, hmδ, hlogn, hn1]

/-- An integer-counting crossing measure on the staircase-supported Liouville cone of gap `τ`
gives the integer gap `τ` (`int_obstr_b`, attainment clause). -/
lemma spin_int_gap_of_measure {a τ : ℝ} (ha : 2 ≤ a) (hτ : 0 < τ)
    (μ : Measure (ℝ × ℝ)) (hμ : IsIntegerCounting μ)
    (hsupp : μ (liouvilleCone τ)ᶜ = 0)
    (hlap : ∀ {β : ℝ}, 0 < β →
      Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * β * (p.1 + p.2))) μ)
    (hcr : ∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
      ∫ p : ℝ × ℝ, spinThermalX βL βR p.1 p.2 ∂μ = -spinThermalXVac a βL βR) :
    τ ∈ spinConstrainedIntGaps a (spinConeB 0) ∧ τ ≤ spinConstrainedIntThreshold a (spinConeB 0) := by
  have hsl : spinConeSlice (spinConeB 0) τ = liouvilleCone τ := spinConeSlice_quadrant τ
  let meas : SpinCrossingMeasureOn a (spinConeSlice (spinConeB 0) τ) :=
    { ν := μ
      supp := by rw [hsl]; exact hsupp
      finite_laplace := fun hβ => hlap hβ
      crossing := fun hL hR => hcr hL hR }
  have hmem : τ ∈ spinConstrainedIntGaps a (spinConeB 0) := ⟨hτ, meas, hμ⟩
  obtain ⟨-, hG, -⟩ := int_obstr_b ha le_rfl (isClosed_spinConeB 0) (isSwapInvariantSet_spinConeB 0)
    subset_rfl ⟨τ, hmem⟩
  exact ⟨hmem, hG.2 hmem⟩

/-- The real spin optimum is at most the spinless one, through `sd:SD` and the Virasoro
identity `Δ_best(c̃) = c̃/12 + T_V(c̃)`. -/
lemma spin_real_le_spinless {a : ℝ} (ha : 2 ≤ a)
    (hpos : 0 < spinCertifiedThr a (spinConeB 0) ∅)
    (hc : 12 * virasoroProblem.totalShift ≤ 12 * a) :
    spinDeltaBestReal a (spinConeB 0) ≤ virasoroProblem.Delta_best (12 * a) := by
  have hR := spinDSD.1 ha le_rfl (isClosed_spinConeB 0) (isSwapInvariantSet_spinConeB 0) subset_rfl
    isCompact_empty (by intro p hp; exact absurd hp (Set.notMem_empty p))
    (Set.empty_subset _) hpos
  obtain ⟨-, -, hcmp⟩ := hR
  rw [Set.image_empty, constrainedThreshold_empty] at hcmp
  have hTV : 0 < virasoroProblem.T_V (12 * a) := lt_of_lt_of_le hpos hcmp
  obtain ⟨-, -, -, hdel⟩ := corollary_E1_exact_gap hc hTV
  unfold spinDeltaBestReal
  rw [hdel]
  linarith

/-- Integer and real optimal gaps are ordered: `Δ^{L,Z}_best ≤ Δ^{L,R}_best` (int_obstr_b). -/
lemma spin_int_le_real {a : ℝ} (ha : 2 ≤ a) (hne : (spinConstrainedIntGaps a (spinConeB 0)).Nonempty) :
    spinDeltaBestInt a (spinConeB 0) ≤ spinDeltaBestReal a (spinConeB 0) := by
  obtain ⟨⟨-, hle⟩, -, -⟩ := int_obstr_b ha le_rfl (isClosed_spinConeB 0)
    (isSwapInvariantSet_spinConeB 0) subset_rfl hne
  unfold spinDeltaBestInt spinDeltaBestReal
  linarith

/-- **INT-7 (`int:cont-spin`), integer half.**  For all large `c`, with `n = c - 1` and
`a = n/12`: the integer optimal gap is at least `n/Λ_V + A_opt n^{1/3} - C₄ log n`, the optimum is
attained by an integer-counting crossing spectrum, and `Δ^{L,Z}_best ≤ Δ^{L,R}_best`. -/
theorem spin_int_lower :
    ∃ C₄ c₄ : ℝ, ∀ c : ℝ, c₄ ≤ c →
      ((c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3) - C₄ * Real.log (c - 1) ≤
          spinDeltaBestInt ((c - 1) / 12) (spinConeB 0)) ∧
      (spinConstrainedIntGaps ((c - 1) / 12) (spinConeB 0)).Nonempty := by
  obtain ⟨Cm, Cp, c₁, hCm, hCp, hc₁, hS4⟩ := spinS4
  obtain ⟨a₄, ha₄, hasymp⟩ := spinCont_shell_asymp
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (spin_regime_eventually (Cm + 1) (by linarith))
  have hev : ∀ᶠ c : ℝ in atTop,
      ((c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3) - (Cm + 2) * Real.log (c - 1) ≤
          spinDeltaBestInt ((c - 1) / 12) (spinConeB 0)) ∧
      (spinConstrainedIntGaps ((c - 1) / 12) (spinConeB 0)).Nonempty := by
    filter_upwards [eventually_ge_atTop c₁, eventually_ge_atTop (12 * a₄ + 40),
      eventually_ge_atTop (N + 1), eventually_ge_atTop (181 : ℝ)] with c h1 h2 h3 h4
    have hn40 : 40 ≤ c - 1 := by linarith
    have hlogpos : 1 / 2 ≤ Real.log (c - 1) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have he : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        have hlt : Real.exp 1 ≤ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      linarith
    set T : ℝ := xiBar * (c - 1) + Aopt * (c - 1) ^ ((1 : ℝ) / 3) - (Cm + 1) * Real.log (c - 1)
      with hT
    have hreg := (hN (c - 1) (by linarith)).1
    have hreg2 := (hN (c - 1) (by linarith)).2
    have hT_lo : (1 / 10 : ℝ) * ((c - 1) / 12) ≤ T := by
      have : (1 / 120 : ℝ) * (c - 1) ≤ T := hreg
      linarith
    have hT_hi : T ≤ (c - 1) / 12 := by
      have : T ≤ (c - 1) / 12 := hreg2
      exact this
    have hT32 : (3 / 2 : ℝ) ≤ T := by
      have : (1 / 120 : ℝ) * (c - 1) ≤ T := hreg
      linarith
    have ha : a₄ ≤ (c - 1) / 12 := by linarith
    have hlt : T < xiBar * (c - 1) + Aopt * (c - 1) ^ ((1 : ℝ) / 3) - Cm * Real.log (c - 1) := by
      rw [hT]
      linarith
    have hS := hS4 h1
    obtain ⟨-, -, -, -, -, hslack, -⟩ := hS
    have hNoSlack : ∀ Φ : ℝ × ℝ → ℝ, ¬ SpinIsSlackFeasible ((c - 1) / 12) T Φ :=
      fun Φ => hslack hlt
    obtain ⟨ν₀, -, hres⟩ := spin_step1_reserve (c := c) (T_log := T) (by linarith) hT32 hNoSlack
    obtain ⟨μ, hμint, hsupp0, hlap, hcr, -, -⟩ := spin_int_measure (a := (c - 1) / 12) (κ := 1)
      (by linarith) ha hT_lo hT_hi (by norm_num) le_rfl hasymp ν₀ hres
    have hsupp : μ (liouvilleCone (T - 1 / 2))ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr (staircaseT_subset_liouvilleCone (by linarith))) hsupp0
    have hgap := spin_int_gap_of_measure (a := (c - 1) / 12) (τ := T - 1 / 2) (by linarith)
      (by linarith) μ hμint hsupp (fun hβ => hlap hβ) (fun hL hR => by rw [hcr hL hR]; ring)
    have hinv : 1 / lambdaV = xiBar + 1 / 12 := by
      rw [xiBar_eq_inv_lambdaV_sub]; ring
    have hlamb : (c - 1) / lambdaV = (c - 1) * (xiBar + 1 / 12) := by
      rw [div_eq_mul_one_div, hinv]
    refine ⟨?_, ⟨_, hgap.1⟩⟩
    unfold spinDeltaBestInt
    have hgap2 := hgap.2
    rw [hlamb]
    rw [hT] at hgap2
    nlinarith [hgap2, hlogpos]
  obtain ⟨c₄, hc₄⟩ := Filter.eventually_atTop.1 hev
  exact ⟨Cm + 2, c₄, fun c hc => hc₄ c hc⟩

/-- **INT-7 (`int:cont-spin`), integer half (`integrality_spin.tex`, Theorem INT-7).**
For all large `c`, with `n = c - 1` and `a = n/12`, there are constants `C₄, C_p, c₄` (not effective,
as in the TeX; `C₄ = C₋ + 2` with `C₋` from `s4:S4`) such that:
(i) the integer optimal gap is at least `n/Λ_V + A_opt n^{1/3} - C₄ log n`;
(ii) the integer optimum is attained by an integer-counting crossing spectrum on the Liouville
quadrant (`int_obstr_b`);
(iii) `Δ^{L,Z}_best ≤ Δ^{L,R}_best`;
(iv) `Δ^{L,R}_best ≤ n/Λ_V + A_opt n^{1/3} + c₀* + c₁ n^{-1/3} + d₂ n^{-2/3} + C_p n^{-1} log n`.
Scope: the statement of Theorem INT-7 for `c ≥ c₄`, with the swap-invariant lower bound in
`int_cont_spin_swap` (`Spin/SpinContSwap`).
Differences from the TeX: (a) `Δ^{L,R}_best` is `a + spinCertifiedThr`, the certified real optimum,
identified in the upper step by the comparison of `sd:SD` (`spinDSD`) with the spinless threshold,
which is the only direction used; (b) the `O(c'^{-1/3})` remainder is written as the explicit
five-term terms `c₁ n^{-1/3} + d₂ n^{-2/3} + C_p n^{-1} log n` of `five_term_upper_vir_uncond`;
(c) the swap clause gives a swap-invariant integer spectrum with the same gap `τ` (an existential
gap), not the swap-invariant supremum, whose equality with the unrestricted optimum is not asserted
in the TeX either; (d) `cos2d_repair` enters only in its existence form, which is all the proof uses.
The proof uses only master results and the INT-7 construction; no hypothesis is assumed. -/
theorem int_cont_spin :
    ∃ C₄ Cp c₄ : ℝ, ∀ c : ℝ, c₄ ≤ c →
      ((c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3) - C₄ * Real.log (c - 1) ≤
          spinDeltaBestInt ((c - 1) / 12) (spinConeB 0)) ∧
      (∃ meas : SpinCrossingMeasureOn ((c - 1) / 12)
          (spinConeSlice (spinConeB 0) (spinConstrainedIntThreshold ((c - 1) / 12) (spinConeB 0))),
        IsIntegerCounting meas.ν) ∧
      spinDeltaBestInt ((c - 1) / 12) (spinConeB 0) ≤
        spinDeltaBestReal ((c - 1) / 12) (spinConeB 0) ∧
      spinDeltaBestReal ((c - 1) / 12) (spinConeB 0) ≤
        (c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3) + FiveTerm.c0Star +
          FiveTerm.c1Langer * (c - 1) ^ (-(1 / 3) : ℝ) + FiveTerm.d2Star * (c - 1) ^ (-(2 / 3) : ℝ) +
          Cp * (c - 1) ^ (-1 : ℝ) * Real.log (c - 1) := by
  obtain ⟨C₄, c₄, hlow⟩ := spin_int_lower
  obtain ⟨Cp, c₀, hup⟩ := FormalResearch.ModularBootstrap.FiveTerm.UpperFiveTermVir.five_term_upper_vir_uncond
  have hev : ∀ᶠ c : ℝ in atTop,
      ((c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3) - C₄ * Real.log (c - 1) ≤
          spinDeltaBestInt ((c - 1) / 12) (spinConeB 0)) ∧
      (∃ meas : SpinCrossingMeasureOn ((c - 1) / 12)
          (spinConeSlice (spinConeB 0) (spinConstrainedIntThreshold ((c - 1) / 12) (spinConeB 0))),
        IsIntegerCounting meas.ν) ∧
      spinDeltaBestInt ((c - 1) / 12) (spinConeB 0) ≤
        spinDeltaBestReal ((c - 1) / 12) (spinConeB 0) ∧
      spinDeltaBestReal ((c - 1) / 12) (spinConeB 0) ≤
        (c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3) + FiveTerm.c0Star +
          FiveTerm.c1Langer * (c - 1) ^ (-(1 / 3) : ℝ) + FiveTerm.d2Star * (c - 1) ^ (-(2 / 3) : ℝ) +
          Cp * (c - 1) ^ (-1 : ℝ) * Real.log (c - 1) := by
    filter_upwards [eventually_ge_atTop c₄, eventually_ge_atTop (c₀ + 1),
      eventually_ge_atTop (25 : ℝ),
      eventually_ge_atTop (12 * virasoroProblem.totalShift + 1)] with c h1 h2 h3 h4
    have ha : (2 : ℝ) ≤ (c - 1) / 12 := by linarith
    have hlowc := hlow c h1
    obtain ⟨hlb, hne⟩ := hlowc
    have hG := (int_obstr_b ha le_rfl (isClosed_spinConeB 0) (isSwapInvariantSet_spinConeB 0)
      subset_rfl hne).2.1
    have hposR := (int_obstr_b ha le_rfl (isClosed_spinConeB 0) (isSwapInvariantSet_spinConeB 0)
      subset_rfl hne).1.1.trans_le ((int_obstr_b ha le_rfl (isClosed_spinConeB 0)
      (isSwapInvariantSet_spinConeB 0) subset_rfl hne).1.2)
    refine ⟨hlb, hG.1.2, spin_int_le_real ha hne, ?_⟩
    have h12 : 12 * ((c - 1) / 12) = c - 1 := by ring
    have hreal := spin_real_le_spinless ha hposR (by rw [h12]; linarith)
    rw [h12] at hreal
    exact hreal.trans (hup (c - 1) (by linarith))
  obtain ⟨c₅, hc₅⟩ := Filter.eventually_atTop.1 hev
  exact ⟨C₄, Cp, c₅, fun c hc => hc₅ c hc⟩


/-! ### Axiom guards -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.xiBar_strict_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.xiBar_strict_bounds

/-- info: 'FormalResearch.ModularBootstrap.Spin.spin_regime_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spin_regime_eventually

/-- info: 'FormalResearch.ModularBootstrap.Spin.spin_int_gap_of_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spin_int_gap_of_measure

/-- info: 'FormalResearch.ModularBootstrap.Spin.spin_real_le_spinless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spin_real_le_spinless

/-- info: 'FormalResearch.ModularBootstrap.Spin.spin_int_le_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spin_int_le_real

/-- info: 'FormalResearch.ModularBootstrap.Spin.spin_int_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spin_int_lower

/-- info: 'FormalResearch.ModularBootstrap.Spin.int_cont_spin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.int_cont_spin

end FormalResearch.ModularBootstrap.Spin
