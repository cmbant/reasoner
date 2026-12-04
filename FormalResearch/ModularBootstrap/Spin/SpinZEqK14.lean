module

public import FormalResearch.ModularBootstrap.Spin.SpinZWienerH13
public import FormalResearch.ModularBootstrap.Spin.SpinZH8Pairing
public import FormalResearch.ModularBootstrap.Spin.SpinZDensityFactor

/-!
# SPIN-Z: strip-edge bound `eq:K14` for the `P_4` (and general Wiener) multiplied slice

Paper II, `spinning_integer_exact_slope.tex`, Lemma K.1 (`spinnotes:K1`) item (2), equation
`eq:K14`; `spinning_integer_multipliers.tex`, Section `isl:H1`(1)–(3), equations `isl:eq-H6`,
`isl:eq-H7`, `isl:eq-H15`.

For a general absolutely summable multiplier sequence `m : ℕ → ℂ` (`∑' n, ‖m n‖ < ∞`), define
the multiplied `(N, μ)`-step slice
`multSlice a Φ N μ j k m b = ∑' n, m n * h8F a Φ N μ (j + k + n) b`
and the multiplied spectral density
`rhoMult a N μ j k m b E J = ∑' n, m n * rhoTot a N μ (j + k + n) b E J`.

1. **Exact multiplied pairing (`isl:eq-H6`, `spinZ_eqH6_pairing`) and `M[Φ]` transfer
   (`norm_multSlice_le_of_rhoMult_le`):** Fubini interchange (`spinZ_eqL3_strip`,
   `norm_rhoTot_le_L11`, `Summable.tsum_comm'`, `integral_tsum_of_summable_integral_norm`) writes
   `multSlice` as the pairing of `spinEvalT Φ` against `rhoMult`, so any pointwise domination
   `‖rhoMult‖ ≤ K_pt * (rhoV + ρB)` transfers immediately to `‖multSlice‖ ≤ 2 * K_pt * M[Φ]`.
2. **`c ≥ 2` contribution (`norm_rhoMultGe2_le`):** summing `spinZ_L11` (`eq:L11`) against `‖m n‖`
   via the Wiener bound `∑' n, ‖m n‖ ≤ exp(a W)` (`eq:K13`, requiring no `1 + 1/a` Cauchy radius)
   yields `O(N² μ a² exp(a (W - γ)) (ρ_V + ρ_B))`.
3. **`c = 1` contribution (`rhoMultC1_eq_K1M_N`, `norm_rhoMultC1_le_wiener`):** `rhoC_factor`
   (`eq:L5`) at `c = 1` (`kloo_one`) expresses the `c = 1` multiplied density in terms of
   `K1M_N a m k (bL u Δ) t_L N` and `K1M_N a m (k + μ) (bL u Δ) t_L N` (`isl:eq-H7`).  Applying
   `eqH13_N_wiener` (`SpinZWienerH13`) and `norm_chiS_le` (`eq:F9`), and comparing
   `min(1, E + J) min(1, E - J) / √(E² - J²) · exp(2 Y)` against `36 a (ρ_V + ρ_B)`
   (`edge_c1_factor_le_rhoV_add_rhoB`, from `rhoV_lower` and the `J = 0, E < 2` floor), yields
   `O((1 + W) N² μ a² (1 + u)² log(2 + a) exp(a E_raw) (ρ_V + ρ_B))`.
4. **Assembly:** combining `c = 1` and `c ≥ 2` gives the general Wiener-algebra edge bound
   `spinZ_eqH15_wiener` / `spinZ_eqH15_wiener_eRaw` (`isl:eq-H15`), and specialising to the total
   symbol `Δ * S.P` for an abstract `S : P4Data` (`‖S.w‖ < 1`, `‖S.qs‖ ≤ 1`) gives **`eq:K14`**
   in both majorant form (`spinZ_eqK14_majorant`), exact `eRawOf` form (`spinZ_eqK14`), and the
   paper's `C_4 N² μ a³ (1 + u)⁴ log(2 + a)` form under `S.W ≤ C_W (1 + u)` (`spinZ_eqK14_paper`).
-/

@[expose] public section

open Complex MeasureTheory Set Finset Metric Filter Topology
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.NumberTheory

/-! ### Section 1: Multiplied slice, multiplied density, and `c = 1` / `c ≥ 2` decomposition -/

/-- The multiplied `(N, μ)`-step slice
`F^{(M, k)}_{Φ, j}(b) = ∑' n, m n * H^{(8, N, μ)}_{Φ, j + k + n}(b)` (`isl:eq-H5`, `spinnotes:K1`(2)). -/
noncomputable def multSlice (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ) (m : ℕ → ℂ) (b : ℂ) : ℂ :=
  ∑' n : ℕ, m n * h8F a Φ N μ (j + k + n) b

/-- The `c ≥ 2` signed density sum `∑_{c ≥ 2} rhoC a N μ c j' b E J`. -/
noncomputable def rhoTotGe2 (a : ℝ) (N μ j' : ℕ) (b : ℂ) (E : ℝ) (J : ℤ) : ℂ :=
  ∑' r : ℕ, rhoC a N μ (r + 1).succPNat j' b E J

/-- The multiplied total density `ρ^{(M, k)}_{a, N, μ, j, b}(E, J)` (`isl:eq-H6`). -/
noncomputable def rhoMult (a : ℝ) (N μ j k : ℕ) (m : ℕ → ℂ) (b : ℂ) (E : ℝ) (J : ℤ) : ℂ :=
  ∑' n : ℕ, m n * rhoTot a N μ (j + k + n) b E J

/-- The `c = 1` multiplied density `∑_n m_n ρ^{(8, N, μ, 1)}_{b, j+k+n}(E, J)` (`isl:eq-H7`). -/
noncomputable def rhoMultC1 (a : ℝ) (N μ j k : ℕ) (m : ℕ → ℂ) (b : ℂ) (E : ℝ) (J : ℤ) : ℂ :=
  ∑' n : ℕ, m n * rhoC a N μ 1 (j + k + n) b E J

/-- The `c ≥ 2` multiplied density `∑_n m_n ∑_{c ≥ 2} ρ^{(8, N, μ, c)}_{b, j+k+n}(E, J)`. -/
noncomputable def rhoMultGe2 (a : ℝ) (N μ j k : ℕ) (m : ℕ → ℂ) (b : ℂ) (E : ℝ) (J : ℤ) : ℂ :=
  ∑' n : ℕ, m n * rhoTotGe2 a N μ (j + k + n) b E J

/-- Splitting `rhoTot` into its `c = 1` and `c ≥ 2` parts. -/
lemma rhoTot_eq_c1_add_ge2 {a : ℝ} (ha : 0 < a) (N μ j' : ℕ) (b : ℂ) {E : ℝ} {J : ℤ}
    (hEJ : |(J : ℝ)| ≤ E) :
    rhoTot a N μ j' b E J = rhoC a N μ 1 j' b E J + rhoTotGe2 a N μ j' b E J := by
  have hs : Summable fun r : ℕ => rhoC a N μ r.succPNat j' b E J :=
    (summable_norm_rhoC ha N μ j' b hEJ).of_norm
  unfold rhoTot rhoTotGe2
  rw [hs.tsum_eq_zero_add]
  rfl

/-- Norm of the `c ≥ 2` signed sum is bounded by `rhoGe2`. -/
lemma norm_rhoTotGe2_le_rhoGe2 {a : ℝ} (ha : 0 < a) (N μ j' : ℕ) (b : ℂ) {E : ℝ} {J : ℤ}
    (hEJ : |(J : ℝ)| ≤ E) :
    ‖rhoTotGe2 a N μ j' b E J‖ ≤ rhoGe2 a N μ j' b E J :=
  norm_tsum_le_tsum_norm (rhoC_tail_two_le ha N μ j' b hEJ).1

/-- Splitting `rhoMult` into its `c = 1` and `c ≥ 2` parts. -/
lemma rhoMult_eq_c1_add_ge2 {a E : ℝ} {J : ℤ} (ha : 100 ≤ a) {N : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N)
    {μ : ℕ} (hμ : 1 ≤ μ) (j k : ℕ) {m : ℕ → ℂ} (hm : Summable fun n => ‖m n‖)
    {b : ℂ} (hb : |b.im| ≤ 1 / 2) (hEJ : |(J : ℝ)| < E) {ρB : ℝ → ℤ → ℝ}
    (hd : NarainDominates a ρB) :
    rhoMult a N μ j k m b E J = rhoMultC1 a N μ j k m b E J + rhoMultGe2 a N μ j k m b E J := by
  have ha0 : 0 < a := by linarith
  have h1 : Summable fun n : ℕ => m n * rhoC a N μ 1 (j + k + n) b E J := by
    refine Summable.of_norm ?_
    refine (hm.mul_right (102400 * π ^ 2 / 3 * (N : ℝ) ^ 2 * a * (rhoV a E J + ρB E J))).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun n => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (spinZ_L11 ha hN hN1 hμ (j + k + n) hb hEJ hd).1 (norm_nonneg _)
  have h2 : Summable fun n : ℕ => m n * rhoTotGe2 a N μ (j + k + n) b E J := by
    refine Summable.of_norm ?_
    refine (hm.mul_right (102400 * π ^ 2 / 3 * ((N : ℝ) ^ 2 + (μ : ℝ)) * a ^ 2 *
        Real.exp (-(gammaK * a)) * (rhoV a E J + ρB E J))).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun n => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((norm_rhoTotGe2_le_rhoGe2 ha0 N μ (j + k + n) b hEJ.le).trans
        (spinZ_L11 ha hN hN1 hμ (j + k + n) hb hEJ hd).2)
      (norm_nonneg _)
  unfold rhoMult rhoMultC1 rhoMultGe2
  rw [← h1.tsum_add h2]
  refine tsum_congr fun n => ?_
  rw [rhoTot_eq_c1_add_ge2 ha0 N μ (j + k + n) b hEJ.le, mul_add]

/-! ### Section 2: Exact multiplied pairing (`isl:eq-H6`) and `M[Φ]` transfer -/

/-- Generic Fubini swap for a summable function on `ℕ × ℤ → ℂ`. -/
private lemma tsum_comm_nat_int (f : ℕ → ℤ → ℂ) (h : Summable (Function.uncurry f)) :
    ∑' n, ∑' J, f n J = ∑' J, ∑' n, f n J :=
  (h.tsum_comm'
    (fun n => h.comp_injective (Prod.mk_right_injective n))
    (fun J => h.comp_injective (Prod.mk_left_injective J))).symm

/-- Measurability of `E ↦ rhoMult a N μ j k m b E J` on `Ioi |J|`. -/
lemma aestronglyMeasurable_rhoMult {a : ℝ} (ha : 100 ≤ a) {N : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N)
    {μ : ℕ} (hμ : 1 ≤ μ) (j k : ℕ) {m : ℕ → ℂ} (hm : Summable fun n => ‖m n‖)
    {b : ℂ} (hb : |b.im| ≤ 1 / 2) (J : ℤ) :
    AEStronglyMeasurable (fun E : ℝ => rhoMult a N μ j k m b E J)
      (volume.restrict (Ioi |(J : ℝ)|)) := by
  obtain ⟨ρB, -, -, hd, -⟩ := exists_measurable_narainDominates a
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun M E => ∑ n ∈ range M, m n * rhoTot a N μ (j + k + n) b E J) (fun M => ?_) ?_
  · exact Finset.aestronglyMeasurable_fun_sum (range M) fun n _ =>
      (aestronglyMeasurable_rhoTot a N μ (j + k + n) b J).const_mul (m n)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
    have hs : Summable fun n : ℕ => m n * rhoTot a N μ (j + k + n) b E J := by
      refine Summable.of_norm ?_
      refine (hm.mul_right (spinL11Const a N μ * (rhoV a E J + ρB E J))).of_nonneg_of_le
        (fun _ => norm_nonneg _) fun n => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_rhoTot_le_L11 ha hN hN1 hμ (j + k + n) hb (mem_Ioi.mp hE) hd) (norm_nonneg _)
    exact hs.hasSum.tendsto_sum_nat

/-- **`isl:eq-H6` (exact multiplied pairing)** for any absolutely summable multiplier `m` and any
`Φ ∈ SpinTestClass a`:
`multSlice a Φ N μ j k m b = -(∑' J : ℤ, ∫ E in Ioi |J|, spinEvalT Φ ((E+J)/2, (E-J)/2) * rhoMult a N μ j k m b E J)`. -/
theorem spinZ_eqH6_pairing {a : ℝ} (ha : 100 ≤ a) {N : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N)
    {μ : ℕ} (hμ : 1 ≤ μ) (j k : ℕ) {m : ℕ → ℂ} (hm : Summable fun n => ‖m n‖)
    {b : ℂ} (hb : |b.im| ≤ 1 / 2) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    multSlice a Φ N μ j k m b =
      -(∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
        ((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoMult a N μ j k m b E J) := by
  have ha0 : 0 < a := by linarith
  have ha2 : 2 ≤ a := by linarith
  obtain ⟨ρB, hρB_nn, hρB_meas, hd, hρB_le⟩ := exists_measurable_narainDominates a
  obtain ⟨C_tr, _, htr⟩ := spinZ_L0b_part1 ha2
  obtain ⟨_, hmu_abs_int, _⟩ := htr hΦ
  have hEval_cont : Continuous (spinEvalT Φ) := by
    unfold spinEvalT
    exact hΦ.cont.comp ((Real.continuous_sqrt.comp (continuous_const.mul continuous_fst)).prodMk
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_snd)))
  let f : ℝ × ℝ → ENNReal := fun p => ENNReal.ofReal |spinEvalT Φ p|
  have hf_meas : Measurable f :=
    ENNReal.measurable_ofReal.comp (measurable_abs.comp hEval_cont.measurable)
  let Benn : ℤ → ENNReal := fun J =>
    (∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (rhoV a E J)) +
    (∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (ρB E J))
  have hBsum_le : (∑' J : ℤ, Benn J) ≤
      ENNReal.ofReal (2 * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
    have hnu : (∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (rhoV a E J)) =
        ∫⁻ p, f p ∂(nuV a) := (lintegral_nuV a hf_meas).symm
    have hB := tsum_lintegral_rhoB_le ha0 hρB_meas hρB_le hf_meas
    have hmu_eq : ∫⁻ p, f p ∂(muPlus a) =
        ENNReal.ofReal (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) :=
      (ofReal_integral_eq_lintegral_ofReal hmu_abs_int
        (Filter.Eventually.of_forall fun _ => abs_nonneg _)).symm
    have h2 : (∫⁻ p, f p ∂(nuV a)) + 2 * (∫⁻ p, f p ∂(narainBeff a)) ≤
        2 * ∫⁻ p, f p ∂(muPlus a) := by
      unfold muPlus
      rw [lintegral_add_measure, mul_add]
      have hle : ∫⁻ p, f p ∂(nuV a) ≤ 2 * ∫⁻ p, f p ∂(nuV a) := by
        calc ∫⁻ p, f p ∂(nuV a) = 1 * ∫⁻ p, f p ∂(nuV a) := (one_mul _).symm
          _ ≤ 2 * ∫⁻ p, f p ∂(nuV a) := by gcongr; norm_num
      exact add_le_add hle le_rfl
    calc ∑' J : ℤ, Benn J
        = (∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (rhoV a E J)) +
          (∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (ρB E J)) := by
            rw [tsum_add]
      _ ≤ (∫⁻ p, f p ∂(nuV a)) + 2 * (∫⁻ p, f p ∂(narainBeff a)) := by rw [hnu]; gcongr
      _ ≤ 2 * ∫⁻ p, f p ∂(muPlus a) := h2
      _ = ENNReal.ofReal (2 * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
          rw [hmu_eq, show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
  have hBsum_lt : (∑' J : ℤ, Benn J) < ⊤ := hBsum_le.trans_lt ENNReal.ofReal_lt_top
  have hB_ne_top : ∀ J : ℤ, Benn J ≠ ⊤ := fun J =>
    ne_of_lt ((le_tsum (fun J' => Benn J') J).trans_lt hBsum_lt)
  let MJ : ℤ → ℝ := fun J => (Benn J).toReal
  have hMJ_nn : ∀ J : ℤ, 0 ≤ MJ J := fun _ => ENNReal.toReal_nonneg
  have hMJ_summ : Summable MJ := ENNReal.summable_toReal (ne_of_lt hBsum_lt)
  set K0 : ℝ := spinL11Const a N μ
  have hK0 : 0 ≤ K0 := spinL11Const_nonneg ha0.le N μ
  -- Uniform-in-`n` row `L¹` bound
  have hrow_int : ∀ (n : ℕ) (J : ℤ), IntegrableOn
      (fun E : ℝ => ((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
        rhoTot a N μ (j + k + n) b E J) (Ioi |(J : ℝ)|) :=
    fun n J => (spinZ_eqL3_strip ha hN hN1 hμ (j + k + n) hb hΦ).1 J
  have hrow_le : ∀ (n : ℕ) (J : ℤ),
      ∫ E in Ioi |(J : ℝ)|,
        ‖((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoTot a N μ (j + k + n) b E J‖ ≤ K0 * MJ J := by
    intro n J
    have hnn : 0 ≤ K0 * MJ J := mul_nonneg hK0 (hMJ_nn J)
    rw [← ENNReal.ofReal_le_ofReal_iff hnn,
      ofReal_integral_eq_lintegral_ofReal (hrow_int n J).norm
        (Filter.Eventually.of_forall fun _ => norm_nonneg _),
      ENNReal.ofReal_mul hK0, ENNReal.ofReal_toReal (hB_ne_top J)]
    have hm1 : Measurable fun E : ℝ => f (sliceMap J E) * ENNReal.ofReal (rhoV a E J) :=
      (hf_meas.comp (measurable_sliceMap J)).mul (ENNReal.measurable_ofReal.comp (measurable_rhoV a J))
    dsimp only [Benn]
    rw [← lintegral_add_left hm1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
    have hEJ : |(J : ℝ)| < E := hE
    have hV_nn : 0 ≤ rhoV a E J := (rhoV_pos ha2 hEJ).le
    have hB_nn : 0 ≤ ρB E J := hρB_nn E J
    have hbd := norm_rhoTot_le_L11 ha hN hN1 hμ (j + k + n) hb hEJ hd
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    dsimp only [f, sliceMap]
    rw [← mul_add, ← ENNReal.ofReal_add hV_nn hB_nn,
      ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul hK0]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2)| * ‖rhoTot a N μ (j + k + n) b E J‖
        ≤ |spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2)| * (K0 * (rhoV a E J + ρB E J)) :=
          mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
      _ = K0 * (|spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2)| * (rhoV a E J + ρB E J)) := by
          ring
  -- Joint `(n, J)` summability for Fubini swap
  let g : ℕ → ℤ → ℂ := fun n J =>
    m n * ∫ E in Ioi |(J : ℝ)|,
      ((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
        rhoTot a N μ (j + k + n) b E J
  have hg_prod : Summable (Function.uncurry g) := by
    have hmaj : Summable fun p : ℕ × ℤ => ‖m p.1‖ * (K0 * MJ p.2) :=
      hm.mul_of_nonneg (hMJ_summ.mul_left K0) (fun _ => norm_nonneg _)
        (fun _ => mul_nonneg hK0 (hMJ_nn _))
    refine Summable.of_norm (hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) fun ⟨n, J⟩ => ?_)
    dsimp only [Function.uncurry_apply_pair, g]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((norm_integral_le_integral_norm _).trans (hrow_le n J)) (norm_nonneg _)
  -- Rewrite `multSlice` via `spinZ_eqL3_strip`, swap `∑' n` and `∑' J`, then swap `∑' n` and `∫ E`
  unfold multSlice
  have hstep1 : (∑' n : ℕ, m n * h8F a Φ N μ (j + k + n) b) = -(∑' n : ℕ, ∑' J : ℤ, g n J) := by
    rw [← tsum_neg]
    refine tsum_congr fun n => ?_
    rw [(spinZ_eqL3_strip ha hN hN1 hμ (j + k + n) hb hΦ).2.2]
    unfold h8Spec
    rw [mul_neg, ← tsum_mul_left]
  rw [hstep1, tsum_comm_nat_int g hg_prod]
  congr 1
  refine tsum_congr fun J => ?_
  have hFint : ∀ n : ℕ, IntegrableOn
      (fun E : ℝ => m n * (((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
        rhoTot a N μ (j + k + n) b E J)) (Ioi |(J : ℝ)|) :=
    fun n => (hrow_int n J).const_mul (m n)
  have hFsum : Summable fun n : ℕ => ∫ E in Ioi |(J : ℝ)|,
      ‖m n * (((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
        rhoTot a N μ (j + k + n) b E J)‖ := by
    refine (hm.mul_right (K0 * MJ J)).of_nonneg_of_le
      (fun _ => setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _) fun n => ?_
    simp_rw [norm_mul]
    rw [integral_const_mul]
    have hcongr : (∫ E in Ioi |(J : ℝ)|,
        ‖((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ)‖ *
          ‖rhoTot a N μ (j + k + n) b E J‖) =
        ∫ E in Ioi |(J : ℝ)|,
          ‖((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
            rhoTot a N μ (j + k + n) b E J‖ :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ => (norm_mul _ _).symm
    rw [hcongr]
    exact mul_le_mul_of_nonneg_left (hrow_le n J) (norm_nonneg _)
  have hgn : ∀ n : ℕ, g n J = ∫ E in Ioi |(J : ℝ)|,
      m n * (((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
        rhoTot a N μ (j + k + n) b E J) := fun n => (integral_const_mul _ _).symm
  simp_rw [hgn]
  rw [integral_tsum_of_summable_integral_norm hFint hFsum]
  refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
  unfold rhoMult
  rw [← tsum_mul_left]
  refine tsum_congr fun n => by ring

/-- **`M[Φ]` transfer for `multSlice`:** if `‖rhoMult a N μ j k m b E J‖ ≤ K_pt * (rhoV + ρB)`
for all `E > |J|` (with `ρB` a measurable Narain-dominating density), then
`‖multSlice a Φ N μ j k m b‖ ≤ 2 * K_pt * ∫ p, |spinEvalT Φ p| ∂(muPlus a)`. -/
theorem norm_multSlice_le_of_rhoMult_le {a Kpt : ℝ} (ha : 100 ≤ a) (hKpt : 0 ≤ Kpt)
    {N : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N) {μ : ℕ} (hμ : 1 ≤ μ) (j k : ℕ)
    {m : ℕ → ℂ} (hm : Summable fun n => ‖m n‖) {b : ℂ} (hb : |b.im| ≤ 1 / 2)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (hpt : ∀ {ρB : ℝ → ℤ → ℝ}, NarainDominates a ρB →
      ∀ {E : ℝ} {J : ℤ}, |(J : ℝ)| < E →
        ‖rhoMult a N μ j k m b E J‖ ≤ Kpt * (rhoV a E J + ρB E J)) :
    ‖multSlice a Φ N μ j k m b‖ ≤ 2 * Kpt * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  have ha0 : 0 < a := by linarith
  have ha2 : 2 ≤ a := by linarith
  obtain ⟨ρB, hρB_nn, hρB_meas, hd, hρB_le⟩ := exists_measurable_narainDominates a
  obtain ⟨C_tr, _, htr⟩ := spinZ_L0b_part1 ha2
  obtain ⟨_, hmu_abs_int, _⟩ := htr hΦ
  have hEval_cont : Continuous (spinEvalT Φ) := by
    unfold spinEvalT
    exact hΦ.cont.comp ((Real.continuous_sqrt.comp (continuous_const.mul continuous_fst)).prodMk
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_snd)))
  let f : ℝ × ℝ → ENNReal := fun p => ENNReal.ofReal |spinEvalT Φ p|
  have hf_meas : Measurable f :=
    ENNReal.measurable_ofReal.comp (measurable_abs.comp hEval_cont.measurable)
  have hrow_enn : ∀ J : ℤ,
      (∫⁻ E in Ioi |(J : ℝ)|,
        ‖((spinEvalT Φ (sliceMap J E) : ℝ) : ℂ) * rhoMult a N μ j k m b E J‖ₑ) ≤
      ENNReal.ofReal Kpt *
        ((∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (rhoV a E J)) +
         (∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (ρB E J))) := by
    intro J
    have hm1 : Measurable fun E : ℝ => f (sliceMap J E) * ENNReal.ofReal (rhoV a E J) :=
      (hf_meas.comp (measurable_sliceMap J)).mul (ENNReal.measurable_ofReal.comp (measurable_rhoV a J))
    rw [← lintegral_add_left hm1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
    have hEJ : |(J : ℝ)| < E := hE
    have hV_nn : 0 ≤ rhoV a E J := (rhoV_pos ha2 hEJ).le
    have hB_nn : 0 ≤ ρB E J := hρB_nn E J
    have hbd := hpt hd hEJ
    have hnorm : ‖((spinEvalT Φ (sliceMap J E) : ℝ) : ℂ) * rhoMult a N μ j k m b E J‖ₑ =
        ENNReal.ofReal (|spinEvalT Φ (sliceMap J E)| * ‖rhoMult a N μ j k m b E J‖) := by
      rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    dsimp only [f]
    rw [← mul_add, ← ENNReal.ofReal_add hV_nn hB_nn,
      ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul hKpt]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |spinEvalT Φ (sliceMap J E)| * ‖rhoMult a N μ j k m b E J‖
        ≤ |spinEvalT Φ (sliceMap J E)| * (Kpt * (rhoV a E J + ρB E J)) :=
          mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
      _ = Kpt * (|spinEvalT Φ (sliceMap J E)| * (rhoV a E J + ρB E J)) := by ring
  have htot_enn :
      (∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|,
        ‖((spinEvalT Φ (sliceMap J E) : ℝ) : ℂ) * rhoMult a N μ j k m b E J‖ₑ) ≤
      ENNReal.ofReal (2 * Kpt * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
    have h1 : (∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|,
          ‖((spinEvalT Φ (sliceMap J E) : ℝ) : ℂ) * rhoMult a N μ j k m b E J‖ₑ) ≤
        ENNReal.ofReal Kpt *
          ((∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (rhoV a E J)) +
           (∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (ρB E J))) := by
      rw [← tsum_add, ← ENNReal.tsum_mul_left]
      exact tsum_le_tsum hrow_enn
    have hnu : (∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (rhoV a E J)) =
        ∫⁻ p, f p ∂(nuV a) := (lintegral_nuV a hf_meas).symm
    have hB := tsum_lintegral_rhoB_le ha0 hρB_meas hρB_le hf_meas
    have hmu_eq : ∫⁻ p, f p ∂(muPlus a) =
        ENNReal.ofReal (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) :=
      (ofReal_integral_eq_lintegral_ofReal hmu_abs_int
        (Filter.Eventually.of_forall fun _ => abs_nonneg _)).symm
    have h2 : (∫⁻ p, f p ∂(nuV a)) + 2 * (∫⁻ p, f p ∂(narainBeff a)) ≤
        2 * ∫⁻ p, f p ∂(muPlus a) := by
      unfold muPlus
      rw [lintegral_add_measure, mul_add]
      have hle : ∫⁻ p, f p ∂(nuV a) ≤ 2 * ∫⁻ p, f p ∂(nuV a) := by
        calc ∫⁻ p, f p ∂(nuV a) = 1 * ∫⁻ p, f p ∂(nuV a) := (one_mul _).symm
          _ ≤ 2 * ∫⁻ p, f p ∂(nuV a) := by gcongr; norm_num
      exact add_le_add hle le_rfl
    calc (∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|,
            ‖((spinEvalT Φ (sliceMap J E) : ℝ) : ℂ) * rhoMult a N μ j k m b E J‖ₑ)
        ≤ ENNReal.ofReal Kpt * ((∫⁻ p, f p ∂(nuV a)) + 2 * (∫⁻ p, f p ∂(narainBeff a))) := by
          rw [← hnu]
          refine h1.trans ?_
          gcongr
      _ ≤ ENNReal.ofReal Kpt * (2 * ∫⁻ p, f p ∂(muPlus a)) := by gcongr
      _ = ENNReal.ofReal (2 * Kpt * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
          rw [hmu_eq, show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
            ← mul_assoc, ← ENNReal.ofReal_mul hKpt, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have htot_lt_top :
      (∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|,
        ‖((spinEvalT Φ (sliceMap J E) : ℝ) : ℂ) * rhoMult a N μ j k m b E J‖ₑ) < ⊤ :=
    htot_enn.trans_lt ENNReal.ofReal_lt_top
  have hint : ∀ J : ℤ, IntegrableOn
      (fun E : ℝ => ((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
        rhoMult a N μ j k m b E J) (Ioi |(J : ℝ)|) := by
    intro J
    have hmeas : AEStronglyMeasurable
        (fun E : ℝ => ((spinEvalT Φ (sliceMap J E) : ℝ) : ℂ) * rhoMult a N μ j k m b E J)
        (volume.restrict (Ioi |(J : ℝ)|)) :=
      ((Complex.continuous_ofReal.comp
        (hEval_cont.comp (by unfold sliceMap; fun_prop))).aestronglyMeasurable).mul
        (aestronglyMeasurable_rhoMult ha hN hN1 hμ j k hm hb J)
    have hfin : HasFiniteIntegral
        (fun E : ℝ => ((spinEvalT Φ (sliceMap J E) : ℝ) : ℂ) * rhoMult a N μ j k m b E J)
        (volume.restrict (Ioi |(J : ℝ)|)) :=
      (le_tsum (fun J' : ℤ => ∫⁻ E in Ioi |(J' : ℝ)|,
        ‖((spinEvalT Φ (sliceMap J' E) : ℝ) : ℂ) * rhoMult a N μ j k m b E J'‖ₑ) J).trans_lt
        htot_lt_top
    exact ⟨hmeas, hfin⟩
  have hrow_eq : ∀ J : ℤ,
      ENNReal.ofReal (∫ E in Ioi |(J : ℝ)|,
        ‖((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoMult a N μ j k m b E J‖) =
      ∫⁻ E in Ioi |(J : ℝ)|,
        ‖((spinEvalT Φ (sliceMap J E) : ℝ) : ℂ) * rhoMult a N μ j k m b E J‖ₑ := by
    intro J
    rw [ofReal_integral_eq_lintegral_ofReal (hint J).norm
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
    unfold sliceMap
    exact ofReal_norm _
  have hsumm : Summable fun J : ℤ =>
      ∫ E in Ioi |(J : ℝ)|,
        ‖((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoMult a N μ j k m b E J‖ := by
    refine (ENNReal.summable_toReal (ne_of_lt htot_lt_top)).congr fun J => ?_
    rw [← hrow_eq J,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _)]
  have hsum_le : (∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
        ‖((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoMult a N μ j k m b E J‖) ≤
      2 * Kpt * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
    have hnn_rhs : 0 ≤ 2 * Kpt * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
      mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _)
    rw [← ENNReal.ofReal_le_ofReal_iff hnn_rhs,
      ENNReal.ofReal_tsum_of_nonneg
        (fun J => setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _) hsumm]
    rw [tsum_congr hrow_eq]
    exact htot_enn
  rw [spinZ_eqH6_pairing ha hN hN1 hμ j k hm hb hΦ, norm_neg]
  have hsn : Summable fun J : ℤ =>
      ‖∫ E in Ioi |(J : ℝ)|,
        ((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
          rhoMult a N μ j k m b E J‖ :=
    hsumm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_integral_le_integral_norm _)
  calc ‖∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
          ((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
            rhoMult a N μ j k m b E J‖
      ≤ ∑' J : ℤ, ‖∫ E in Ioi |(J : ℝ)|,
          ((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
            rhoMult a N μ j k m b E J‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
          ‖((spinEvalT Φ ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2) : ℝ) : ℂ) *
            rhoMult a N μ j k m b E J‖ :=
        hsn.tsum_le_tsum (fun _ => norm_integral_le_integral_norm _) hsumm
    _ ≤ 2 * Kpt * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := hsum_le

/-! ### Section 3: `c ≥ 2` multiplied density bound (`eq:L11` + `eq:K13`) -/

/-- **`c ≥ 2` multiplied density bound** (`eq:L11` summed against `‖m n‖`):
if `∑' n, ‖m n‖ ≤ exp(a W)`, then
`‖rhoMultGe2 a N μ j k m b E J‖ ≤ (204800 π² / 3) N² μ a² exp(a (W - γ)) (ρ_V + ρ_B)`. -/
theorem norm_rhoMultGe2_le {a W E : ℝ} {J : ℤ} (ha : 100 ≤ a) {N : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N)
    {μ : ℕ} (hμ : 1 ≤ μ) (j k : ℕ) {m : ℕ → ℂ} (hm : Summable fun n => ‖m n‖)
    (hmW : ∑' n : ℕ, ‖m n‖ ≤ Real.exp (a * W)) {b : ℂ} (hb : |b.im| ≤ 1 / 2)
    (hEJ : |(J : ℝ)| < E) {ρB : ℝ → ℤ → ℝ} (hd : NarainDominates a ρB) :
    ‖rhoMultGe2 a N μ j k m b E J‖ ≤
      204800 * π ^ 2 / 3 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.exp (a * (W - gammaK)) *
        (rhoV a E J + ρB E J) := by
  have ha0 : 0 < a := by linarith
  have hV := rhoV_pos (by linarith : 2 ≤ a) hEJ
  have hB := rhoB_pos hEJ hd
  set B2 : ℝ := 102400 * π ^ 2 / 3 * ((N : ℝ) ^ 2 + (μ : ℝ)) * a ^ 2 *
    Real.exp (-(gammaK * a)) * (rhoV a E J + ρB E J) with hB2
  have hB2_nn : 0 ≤ B2 := by dsimp [B2]; positivity
  have hpt : ∀ n : ℕ, ‖m n * rhoTotGe2 a N μ (j + k + n) b E J‖ ≤ ‖m n‖ * B2 := fun n => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((norm_rhoTotGe2_le_rhoGe2 ha0 N μ (j + k + n) b hEJ.le).trans
        (spinZ_L11 ha hN hN1 hμ (j + k + n) hb hEJ hd).2)
      (norm_nonneg _)
  have hs : Summable fun n : ℕ => ‖m n * rhoTotGe2 a N μ (j + k + n) b E J‖ :=
    (hm.mul_right B2).of_nonneg_of_le (fun _ => norm_nonneg _) hpt
  have hN1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hμ1' : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hNμ : (N : ℝ) ^ 2 + (μ : ℝ) ≤ 2 * ((N : ℝ) ^ 2 * (μ : ℝ)) := by
    have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hexp : Real.exp (a * W) * Real.exp (-(gammaK * a)) = Real.exp (a * (W - gammaK)) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold rhoMultGe2
  calc ‖∑' n : ℕ, m n * rhoTotGe2 a N μ (j + k + n) b E J‖
      ≤ ∑' n : ℕ, ‖m n * rhoTotGe2 a N μ (j + k + n) b E J‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℕ, ‖m n‖ * B2 := hs.tsum_le_tsum hpt (hm.mul_right B2)
    _ = (∑' n : ℕ, ‖m n‖) * B2 := tsum_mul_right
    _ ≤ Real.exp (a * W) * B2 := mul_le_mul_of_nonneg_right hmW hB2_nn
    _ = 102400 * π ^ 2 / 3 * ((N : ℝ) ^ 2 + (μ : ℝ)) * a ^ 2 *
          (Real.exp (a * W) * Real.exp (-(gammaK * a))) * (rhoV a E J + ρB E J) := by
          dsimp [B2]; ring
    _ = 102400 * π ^ 2 / 3 * ((N : ℝ) ^ 2 + (μ : ℝ)) * a ^ 2 *
          Real.exp (a * (W - gammaK)) * (rhoV a E J + ρB E J) := by rw [hexp]
    _ ≤ 102400 * π ^ 2 / 3 * (2 * ((N : ℝ) ^ 2 * (μ : ℝ))) * a ^ 2 *
          Real.exp (a * (W - gammaK)) * (rhoV a E J + ρB E J) := by gcongr
    _ = 204800 * π ^ 2 / 3 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.exp (a * (W - gammaK)) *
          (rhoV a E J + ρB E J) := by ring

/-! ### Section 4: `c = 1` factorisation (`isl:eq-H7`), `(ρ_V + ρ_B)` comparison, and `c = 1` bound -/

/-- **`isl:eq-H7` (`N`-step form)**: for `a > 0`, `b = u + i/2`, `Δ = j / (2a)`, `E > |J|`, and any
absolutely summable `m`, `rhoMultC1` factors in terms of `K1M_N` at `bL u Δ` and `chiS`. -/
theorem rhoMultC1_eq_K1M_N {a u E : ℝ} {J : ℤ} (ha : 0 < a) (N μ j k : ℕ)
    {m : ℕ → ℂ} (hm : Summable fun n => ‖m n‖) (hEJ : |(J : ℝ)| < E) :
    rhoMultC1 a N μ j k m ((u : ℂ) + I / 2) E J =
      ((2 / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) : ℝ) : ℂ) *
        (K1M_N a m (k : ℝ) (bL u ((j : ℝ) / (2 * a))) ((E + (J : ℝ)) / 2) N *
            chiS a 1 0 N ((u : ℂ) + I / 2) (E - (J : ℝ)) -
         K1M_N a m ((k : ℝ) + (μ : ℝ)) (bL u ((j : ℝ) / (2 * a))) ((E + (J : ℝ)) / 2) N *
            chiS a 1 μ N ((u : ℂ) + I / 2) (E - (J : ℝ))) := by
  set b : ℂ := (u : ℂ) + I / 2
  set Δ : ℝ := (j : ℝ) / (2 * a)
  set w : ℂ := bL u Δ
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h2aw : 2 * (a : ℂ) * w ^ 2 = 2 * (a : ℂ) * b ^ 2 + (j : ℂ) := by
    dsimp only [w, b, Δ]
    rw [bL_sq]
    push_cast
    field_simp [ha0]
  have hEJ_add : 0 ≤ E + (J : ℝ) := by linarith [(abs_lt.mp hEJ).1]
  have h1_eq : ∀ n : ℕ, chiS a 1 ((j + k + n : ℕ) : ℝ) (N : ℝ) b (E + (J : ℝ)) =
      chiC 1 (2 * (a : ℂ) * w ^ 2 + (k : ℝ) + n) ((((E + (J : ℝ)) / 2 : ℝ) : ℂ)) -
      chiC 1 (2 * (a : ℂ) * w ^ 2 + (k : ℝ) + n + (N : ℂ)) ((((E + (J : ℝ)) / 2 : ℝ) : ℂ)) := by
    intro n
    unfold chiS
    have harg1 : 2 * (a : ℂ) * b ^ 2 + (((j + k + n : ℕ) : ℝ) : ℂ) =
        2 * (a : ℂ) * w ^ 2 + (k : ℝ) + n := by
      rw [h2aw]; push_cast; ring
    have harg1' : 2 * (a : ℂ) * b ^ 2 + (((j + k + n : ℕ) : ℝ) : ℂ) + ((N : ℝ) : ℂ) =
        2 * (a : ℂ) * w ^ 2 + (k : ℝ) + n + (N : ℂ) := by
      rw [harg1]; push_cast; ring
    have harg2 : (((E + (J : ℝ) : ℝ) : ℂ) / 2) = ((((E + (J : ℝ)) / 2 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [harg1', harg1, harg2]
  have h2_eq : ∀ n : ℕ, chiS a 1 (((j + k + n : ℕ) : ℝ) + (μ : ℝ)) (N : ℝ) b (E + (J : ℝ)) =
      chiC 1 (2 * (a : ℂ) * w ^ 2 + ((k : ℝ) + (μ : ℝ)) + n) ((((E + (J : ℝ)) / 2 : ℝ) : ℂ)) -
      chiC 1 (2 * (a : ℂ) * w ^ 2 + ((k : ℝ) + (μ : ℝ)) + n + (N : ℂ))
        ((((E + (J : ℝ)) / 2 : ℝ) : ℂ)) := by
    intro n
    unfold chiS
    have harg1 : 2 * (a : ℂ) * b ^ 2 + ((((j + k + n : ℕ) : ℝ) + (μ : ℝ) : ℝ) : ℂ) =
        2 * (a : ℂ) * w ^ 2 + ((k : ℝ) + (μ : ℝ)) + n := by
      rw [h2aw]; push_cast; ring
    have harg1' : 2 * (a : ℂ) * b ^ 2 + ((((j + k + n : ℕ) : ℝ) + (μ : ℝ) : ℝ) : ℂ) +
        ((N : ℝ) : ℂ) =
        2 * (a : ℂ) * w ^ 2 + ((k : ℝ) + (μ : ℝ)) + n + (N : ℂ) := by
      rw [harg1]; push_cast; ring
    have harg2 : (((E + (J : ℝ) : ℝ) : ℂ) / 2) = ((((E + (J : ℝ)) / 2 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [harg1', harg1, harg2]
  have hterm : ∀ n : ℕ,
      m n * rhoC a N μ 1 (j + k + n) b E J =
        ((2 / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) : ℝ) : ℂ) *
          ((m n * (chiC 1 (2 * (a : ℂ) * w ^ 2 + (k : ℝ) + n) ((((E + (J : ℝ)) / 2 : ℝ) : ℂ)) -
              chiC 1 (2 * (a : ℂ) * w ^ 2 + (k : ℝ) + n + (N : ℂ))
                ((((E + (J : ℝ)) / 2 : ℝ) : ℂ)))) *
            chiS a 1 0 N b (E - (J : ℝ)) -
           (m n * (chiC 1 (2 * (a : ℂ) * w ^ 2 + ((k : ℝ) + (μ : ℝ)) + n)
                ((((E + (J : ℝ)) / 2 : ℝ) : ℂ)) -
              chiC 1 (2 * (a : ℂ) * w ^ 2 + ((k : ℝ) + (μ : ℝ)) + n + (N : ℂ))
                ((((E + (J : ℝ)) / 2 : ℝ) : ℂ)))) *
            chiS a 1 μ N b (E - (J : ℝ))) := by
    intro n
    rw [rhoC_factor N μ 1 (one_dvd N) (j + k + n) b E J]
    simp only [PNat.one_coe, Nat.cast_one, one_mul, kloo_one, mul_one]
    rw [h1_eq n, h2_eq n]
    set X1 := chiC 1 (2 * (a : ℂ) * w ^ 2 + (k : ℝ) + n) ((((E + (J : ℝ)) / 2 : ℝ) : ℂ)) -
      chiC 1 (2 * (a : ℂ) * w ^ 2 + (k : ℝ) + n + (N : ℂ)) ((((E + (J : ℝ)) / 2 : ℝ) : ℂ))
    set X2 := chiC 1 (2 * (a : ℂ) * w ^ 2 + ((k : ℝ) + (μ : ℝ)) + n)
        ((((E + (J : ℝ)) / 2 : ℝ) : ℂ)) -
      chiC 1 (2 * (a : ℂ) * w ^ 2 + ((k : ℝ) + (μ : ℝ)) + n + (N : ℂ))
        ((((E + (J : ℝ)) / 2 : ℝ) : ℂ))
    set Y1 := chiS a 1 0 N b (E - (J : ℝ))
    set Y2 := chiS a 1 μ N b (E - (J : ℝ))
    set C0 := ((2 / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) : ℝ) : ℂ)
    ring
  have hs1 : Summable fun n : ℕ =>
      (m n * (chiC 1 (2 * (a : ℂ) * w ^ 2 + (k : ℝ) + n) ((((E + (J : ℝ)) / 2 : ℝ) : ℂ)) -
          chiC 1 (2 * (a : ℂ) * w ^ 2 + (k : ℝ) + n + (N : ℂ)) ((((E + (J : ℝ)) / 2 : ℝ) : ℂ)))) *
        chiS a 1 0 N b (E - (J : ℝ)) := by
    have hbase : Summable fun n : ℕ =>
        m n * (chiC 1 (2 * (a : ℂ) * w ^ 2 + (k : ℝ) + n) ((((E + (J : ℝ)) / 2 : ℝ) : ℂ)) -
          chiC 1 (2 * (a : ℂ) * w ^ 2 + (k : ℝ) + n + (N : ℂ))
            ((((E + (J : ℝ)) / 2 : ℝ) : ℂ))) := by
      refine Summable.of_norm ?_
      set Mchi : ℝ := min 2 (4 * π ^ 2 * (N : ℝ) * (E + (J : ℝ)) / 1 ^ 2) *
        Real.exp (4 * π * Real.sqrt a * |b.im| * Real.sqrt (E + (J : ℝ)) / 1)
      refine (hm.mul_right Mchi).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
      rw [← h1_eq n, norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_chiS_le ha one_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _) hEJ_add b) (norm_nonneg _)
    exact hbase.mul_right _
  have hs2 : Summable fun n : ℕ =>
      (m n * (chiC 1 (2 * (a : ℂ) * w ^ 2 + ((k : ℝ) + (μ : ℝ)) + n)
            ((((E + (J : ℝ)) / 2 : ℝ) : ℂ)) -
          chiC 1 (2 * (a : ℂ) * w ^ 2 + ((k : ℝ) + (μ : ℝ)) + n + (N : ℂ))
            ((((E + (J : ℝ)) / 2 : ℝ) : ℂ)))) *
        chiS a 1 μ N b (E - (J : ℝ)) := by
    have hbase : Summable fun n : ℕ =>
        m n * (chiC 1 (2 * (a : ℂ) * w ^ 2 + ((k : ℝ) + (μ : ℝ)) + n)
              ((((E + (J : ℝ)) / 2 : ℝ) : ℂ)) -
            chiC 1 (2 * (a : ℂ) * w ^ 2 + ((k : ℝ) + (μ : ℝ)) + n + (N : ℂ))
              ((((E + (J : ℝ)) / 2 : ℝ) : ℂ))) := by
      refine Summable.of_norm ?_
      set Mchi : ℝ := min 2 (4 * π ^ 2 * (N : ℝ) * (E + (J : ℝ)) / 1 ^ 2) *
        Real.exp (4 * π * Real.sqrt a * |b.im| * Real.sqrt (E + (J : ℝ)) / 1)
      refine (hm.mul_right Mchi).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
      rw [← h2_eq n, norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_chiS_le ha one_pos (by positivity) (Nat.cast_nonneg _) hEJ_add b) (norm_nonneg _)
    exact hbase.mul_right _
  unfold rhoMultC1 K1M_N
  simp_rw [hterm]
  rw [tsum_mul_left, hs1.tsum_sub hs2, tsum_mul_right, tsum_mul_right]
  simp only [Complex.ofReal_add]

/-- Comparison of the `c = 1` edge factor against `ρ_V + ρ_B`: for `a ≥ 100` and all `E > |J|`,
`min(1, E + J) min(1, E - J) / √(E² - J²) · exp(2 Y) ≤ 36 a (ρ_V + ρ_B)`. -/
lemma edge_c1_factor_le_rhoV_add_rhoB {a E : ℝ} {J : ℤ} (ha : 100 ≤ a)
    (hEJ : |(J : ℝ)| < E) {ρB : ℝ → ℤ → ℝ} (hd : NarainDominates a ρB) :
    min 1 (E + (J : ℝ)) * min 1 (E - (J : ℝ)) / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) *
        Real.exp (2 * yExp a E J) ≤
      36 * a * (rhoV a E J + ρB E J) := by
  have ha0 : 0 < a := by linarith
  have ha2 : 2 ≤ a := by linarith
  have hV := rhoV_pos ha2 hEJ
  have hB := rhoB_pos hEJ hd
  by_cases hmax : 2 ≤ E + (J : ℝ) ∨ 2 ≤ E - (J : ℝ)
  · have hlow := rhoV_lower ha2 hEJ hmax
    have h1 : min 1 (E + (J : ℝ)) * min 1 (E - (J : ℝ)) / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) *
          Real.exp (2 * yExp a E J) ≤ 36 * a * rhoV a E J := by
      have heq : min 1 (E + (J : ℝ)) * min 1 (E - (J : ℝ)) / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) *
            Real.exp (2 * yExp a E J) =
          36 * a * (1 / 36 / a * (min 1 (E + (J : ℝ)) * min 1 (E - (J : ℝ))) *
            Real.exp (2 * yExp a E J) / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) := by
        field_simp [ha0.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_left hlow (by positivity)
    nlinarith
  · push Not at hmax
    obtain ⟨hJ, hE2⟩ := J_zero_of_not_max hEJ (not_le.mpr hmax.1) (not_le.mpr hmax.2)
    subst hJ
    have hE0 : 0 < E := by simpa using hEJ
    have hY : yExp a E 0 ≤ gammaK * a := by
      have hy : yExp a E 0 = 2 * π * Real.sqrt (a * E) := by
        rw [yExp_eq ha0.le]
        simp only [Int.cast_zero, add_zero, sub_zero]
        rw [Real.sqrt_mul ha0.le]; ring
      have hsq : (2 * π * Real.sqrt (a * E)) ^ 2 = 4 * π ^ 2 * (a * E) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hg := gammaK_gt
      have hp := Real.pi_lt_d2
      have hp0 := Real.pi_pos
      rw [hy]
      by_contra hc
      have hc := not_le.mp hc
      have h0 : 0 ≤ gammaK * a := by nlinarith
      have : (gammaK * a) ^ 2 < (2 * π * Real.sqrt (a * E)) ^ 2 := by nlinarith
      rw [hsq] at this
      have hπ2 : π ^ 2 < 9.93 := by nlinarith
      have h1 : 4 * π ^ 2 * (a * E) < 8 * π ^ 2 * a := by
        nlinarith [mul_pos hp0 hp0, mul_pos (mul_pos hp0 hp0) ha0]
      have h2 : 0.81 * a ^ 2 ≤ (gammaK * a) ^ 2 := by
        have h9 : 0.9 * a ≤ gammaK * a := by nlinarith
        have := pow_le_pow_left₀ (by positivity) h9 2
        nlinarith
      nlinarith [mul_pos ha0 ha0]
    have hex : Real.exp (2 * yExp a E 0) ≤ lamA a := by
      unfold lamA; exact Real.exp_le_exp.mpr (by nlinarith)
    have h10 := rhoFib_10_ge (a := a) (s := E / 2) (by linarith)
    have e2 : 2 * (E / 2) = E := by ring
    rw [e2] at h10
    have hd10 := hd.fib_10 E hE0
    have hmin : min 1 (E / 2) = E / 2 := min_eq_right (by linarith)
    rw [hmin] at h10
    have hden : (1 + E / 2) ^ 2 ≤ 4 := by nlinarith
    have hΛ := lamA_pos a
    have h3 : E / 32 ≤ 1 / 4 * (E / 2) / (1 + E / 2) ^ 2 := by
      have : 1 / 4 * (E / 2) / 4 ≤ 1 / 4 * (E / 2) / (1 + E / 2) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      linarith
    have hfl : E / 32 * lamA a ≤ ρB E 0 * E :=
      calc E / 32 * lamA a ≤ 1 / 4 * (E / 2) / (1 + E / 2) ^ 2 * lamA a :=
            mul_le_mul_of_nonneg_right h3 hΛ.le
        _ ≤ rhoFib Rone a E * E := h10
        _ ≤ ρB E 0 * E := mul_le_mul_of_nonneg_right hd10 hE0.le
    have hfl' : lamA a ≤ 32 * ρB E 0 := by
      have : E * lamA a ≤ E * (32 * ρB E 0) := by linarith
      exact le_of_mul_le_mul_left this hE0
    have hsqrt : Real.sqrt (E ^ 2 - ((0 : ℤ) : ℝ) ^ 2) = E := by
      simp [Real.sqrt_sq hE0.le]
    have hm : min 1 E * min 1 E / E ≤ 1 := by
      rw [div_le_one hE0]
      exact min_mul_min_le hE0.le
    rw [hsqrt]
    simp only [Int.cast_zero, add_zero, sub_zero]
    calc min 1 E * min 1 E / E * Real.exp (2 * yExp a E 0)
        ≤ 1 * Real.exp (2 * yExp a E 0) := mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
      _ = Real.exp (2 * yExp a E 0) := one_mul _
      _ ≤ lamA a := hex
      _ ≤ 32 * ρB E 0 := hfl'
      _ ≤ 36 * a * (rhoV a E 0 + ρB E 0) := by nlinarith

/-- Bound on the right-moving chiral factor `chiS a 1 kR N (u + i/2) (E - J)`. -/
private lemma norm_chiS_edge_le {a u kR tR2 : ℝ} {N : ℕ} (ha : 0 < a) (hN : 1 ≤ N)
    (hkR : 0 ≤ kR) (htR : 0 ≤ tR2) :
    ‖chiS a 1 kR N ((u : ℂ) + I / 2) tR2‖ ≤
      4 * π ^ 2 * (N : ℝ) * min 1 tR2 * Real.exp (2 * π * Real.sqrt (a * tR2)) := by
  have h1 := norm_chiS_le ha one_pos hkR (Nat.cast_nonneg N) htR ((u : ℂ) + I / 2)
  have him : |((u : ℂ) + I / 2).im| = 1 / 2 := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.div_ofNat_im, Complex.I_im, zero_add]
    norm_num
  have hexp : 4 * π * Real.sqrt a * |((u : ℂ) + I / 2).im| * Real.sqrt tR2 / 1 =
      2 * π * Real.sqrt (a * tR2) := by
    rw [him, Real.sqrt_mul ha.le]
    ring
  rw [hexp] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpi : (2 : ℝ) ≤ 4 * π ^ 2 * (N : ℝ) := by
    have := Real.pi_gt_three
    nlinarith
  rw [mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 4 * π ^ 2 * (N : ℝ))]
  refine le_min ?_ ?_
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (le_of_eq (by ring))

/-- **`c = 1` multiplied density bound (Wiener-algebra form)**:
for `a ≥ 100`, `1 ≤ N`, `1 ≤ μ`, `0 ≤ u`, `Δ = j / (2a) ≤ 2/25`, `P` holomorphic on `ball 0 R`
(`R > 1`) with `P 0 = 0`, `∑' r, ‖P^{(r)}(0)/r!‖ ≤ W`, and any edge majorant `E_maj`:
`‖rhoMultC1‖ ≤ 576 π² (896 W + 1536) N² μ a² (1 + u)² log(2 + a) exp(a E_maj) (ρ_V + ρ_B)`. -/
theorem norm_rhoMultC1_le_wiener {R W : ℝ} (hR : 1 < R) {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P (ball 0 R)) (hP0 : P 0 = 0)
    (hp : Summable fun r => ‖iteratedDeriv r P 0 / r.factorial‖)
    (hW : ∑' r, ‖iteratedDeriv r P 0 / r.factorial‖ ≤ W)
    {a u E Emaj : ℝ} {J : ℤ} {N μ j k : ℕ}
    (ha : 100 ≤ a) (hN : 1 ≤ N) (hμ : 1 ≤ μ) (hu : 0 ≤ u)
    (hΔ1 : (j : ℝ) / (2 * a) ≤ 2 / 25) (hEJ : |(J : ℝ)| < E)
    (hEmaj : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Ioo (-(π / 2)) (π / 2),
      edgeQuad u ((j : ℝ) / (2 * a)) r θ + (P (qEdge u ((j : ℝ) / (2 * a)) r θ)).re ≤ Emaj)
    {ρB : ℝ → ℤ → ℝ} (hd : NarainDominates a ρB) :
    ‖rhoMultC1 a N μ j k (multCoeff a P) ((u : ℂ) + I / 2) E J‖ ≤
      576 * π ^ 2 * (896 * W + 1536) * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
        Real.log (2 + a) * Real.exp (a * Emaj) * (rhoV a E J + ρB E J) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hW0 : 0 ≤ W := (tsum_nonneg fun _ => norm_nonneg _).trans hW
  have hΔ0 : 0 ≤ (j : ℝ) / (2 * a) := by positivity
  have htL : 0 < (E + (J : ℝ)) / 2 := by linarith [(abs_lt.mp hEJ).1]
  have htR : 0 ≤ E - (J : ℝ) := by linarith [(abs_lt.mp hEJ).2]
  have hr_pos : 0 < Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := sqrt_E2_pos hEJ
  have hm := summable_norm_multCoeff_wiener a (zero_lt_one.trans hR) hP hP0 hp
  rw [rhoMultC1_eq_K1M_N ha0 N μ j k hm hEJ]
  have hK1 := eqH13_N_wiener hR hP hP0 hp hW hN ha1 htL hu hΔ0 hΔ1 (Nat.cast_nonneg k) hEmaj
  have hK2 := eqH13_N_wiener hR hP hP0 hp hW hN ha1 htL hu hΔ0 hΔ1
    (by positivity : 0 ≤ (k : ℝ) + (μ : ℝ)) hEmaj
  have h2tL : 2 * ((E + (J : ℝ)) / 2) = E + (J : ℝ) := by ring
  have h2atL : 2 * a * ((E + (J : ℝ)) / 2) = a * (E + (J : ℝ)) := by ring
  rw [h2tL, h2atL] at hK1 hK2
  have hS1 := norm_chiS_edge_le (u := u) (kR := 0) ha0 hN le_rfl htR
  have hS2 := norm_chiS_edge_le (u := u) (kR := (μ : ℝ)) ha0 hN (Nat.cast_nonneg μ) htR
  set KL : ℝ := (896 * W + 1536) * (N : ℝ) * Real.sqrt a * (1 + u) ^ 2 * Real.log (2 + a) *
    min 1 (E + (J : ℝ)) * Real.exp (2 * π * Real.sqrt (a * (E + (J : ℝ))) + a * Emaj) with hKL
  set KR : ℝ := 4 * π ^ 2 * (N : ℝ) * min 1 (E - (J : ℝ)) *
    Real.exp (2 * π * Real.sqrt (a * (E - (J : ℝ)))) with hKR
  have hKL_nn : 0 ≤ KL := by
    dsimp [KL]
    have : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith)
    have : 0 ≤ min 1 (E + (J : ℝ)) := le_min zero_le_one (by linarith)
    positivity
  have hKR_nn : 0 ≤ KR := by
    dsimp [KR]
    have : 0 ≤ min 1 (E - (J : ℝ)) := le_min zero_le_one htR
    positivity
  have hdiff : ‖K1M_N a (multCoeff a P) (k : ℝ) (bL u ((j : ℝ) / (2 * a))) ((E + (J : ℝ)) / 2) N *
        chiS a 1 0 N ((u : ℂ) + I / 2) (E - (J : ℝ)) -
      K1M_N a (multCoeff a P) ((k : ℝ) + (μ : ℝ)) (bL u ((j : ℝ) / (2 * a)))
        ((E + (J : ℝ)) / 2) N * chiS a 1 μ N ((u : ℂ) + I / 2) (E - (J : ℝ))‖ ≤ 2 * (KL * KR) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul hK1 hS1 (norm_nonneg _) hKL_nn
    have h2 := mul_le_mul hK2 hS2 (norm_nonneg _) hKL_nn
    linarith
  have hexpY : Real.exp (2 * π * Real.sqrt (a * (E + (J : ℝ))) + a * Emaj) *
      Real.exp (2 * π * Real.sqrt (a * (E - (J : ℝ)))) =
      Real.exp (a * Emaj) * Real.exp (2 * yExp a E J) := by
    rw [← Real.exp_add, ← Real.exp_add, yExp_eq ha0.le, Real.sqrt_mul ha0.le, Real.sqrt_mul ha0.le]
    congr 1; ring
  have hfac := edge_c1_factor_le_rhoV_add_rhoB ha hEJ hd
  have hV_nn : 0 ≤ rhoV a E J := (rhoV_pos (by linarith) hEJ).le
  have hB_nn : 0 ≤ ρB E J := (rhoB_pos hEJ hd).le
  have hL_nn : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith)
  have hpre_nn : 0 ≤ 16 * π ^ 2 * (896 * W + 1536) * (N : ℝ) ^ 2 * Real.sqrt a * (1 + u) ^ 2 *
      Real.log (2 + a) * Real.exp (a * Emaj) := by positivity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc 2 / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) * _
      ≤ 2 / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) * (2 * (KL * KR)) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = 16 * π ^ 2 * (896 * W + 1536) * (N : ℝ) ^ 2 * Real.sqrt a * (1 + u) ^ 2 *
          Real.log (2 + a) *
          (Real.exp (2 * π * Real.sqrt (a * (E + (J : ℝ))) + a * Emaj) *
            Real.exp (2 * π * Real.sqrt (a * (E - (J : ℝ))))) *
          (min 1 (E + (J : ℝ)) * min 1 (E - (J : ℝ)) / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) := by
          dsimp [KL, KR]; ring
    _ = (16 * π ^ 2 * (896 * W + 1536) * (N : ℝ) ^ 2 * Real.sqrt a * (1 + u) ^ 2 *
          Real.log (2 + a) * Real.exp (a * Emaj)) *
          (min 1 (E + (J : ℝ)) * min 1 (E - (J : ℝ)) / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) *
            Real.exp (2 * yExp a E J)) := by
          rw [hexpY]; ring
    _ ≤ (16 * π ^ 2 * (896 * W + 1536) * (N : ℝ) ^ 2 * Real.sqrt a * (1 + u) ^ 2 *
          Real.log (2 + a) * Real.exp (a * Emaj)) * (36 * a * (rhoV a E J + ρB E J)) :=
        mul_le_mul_of_nonneg_left hfac hpre_nn
    _ = 576 * π ^ 2 * (896 * W + 1536) * (N : ℝ) ^ 2 * (a * Real.sqrt a) * (1 + u) ^ 2 *
          Real.log (2 + a) * Real.exp (a * Emaj) * (rhoV a E J + ρB E J) := by ring
    _ ≤ 576 * π ^ 2 * (896 * W + 1536) * (N : ℝ) ^ 2 * ((μ : ℝ) * a ^ 2) * (1 + u) ^ 2 *
          Real.log (2 + a) * Real.exp (a * Emaj) * (rhoV a E J + ρB E J) := by
        have hμ1' : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
        have hsa : Real.sqrt a ≤ a := by
          rw [Real.sqrt_le_left ha0.le]
          nlinarith
        have h1 : a * Real.sqrt a ≤ (μ : ℝ) * a ^ 2 := by
          calc a * Real.sqrt a ≤ a * a := mul_le_mul_of_nonneg_left hsa ha0.le
            _ = 1 * a ^ 2 := by ring
            _ ≤ (μ : ℝ) * a ^ 2 := mul_le_mul_of_nonneg_right hμ1' (sq_nonneg a)
        gcongr
    _ = _ := by ring

/-! ### Section 5: Headlines — Wiener `isl:eq-H15` and `P_4` `eq:K14` -/

/-- **`isl:eq-H15` (Wiener-algebra strip-edge bound, majorant form):**
for any symbol `P` holomorphic on `Metric.ball 0 R` (`R > 1`) with `P 0 = 0`,
`∑' r, ‖P^{(r)}(0)/r!‖ ≤ W`, and any edge majorant `Emaj` of
`edgeQuad u Δ r θ + Re P(qEdge u Δ r θ)` (`Δ = j / (2a) ≤ 2/25`), uniformly for `a ≥ 100`,
`u ≥ 0`, `6 ∣ N`, `1 ≤ N`, `1 ≤ μ`, `k : ℕ`, `Φ ∈ SpinTestClass a`:
`‖multSlice a Φ N μ j k (multCoeff a P) (u + i/2)‖ ≤ 2000000 π² (1 + W) N² μ a² (1 + u)² log(2 + a)
exp(a * max Emaj (W - γ)) M[Φ]`. -/
theorem spinZ_eqH15_wiener {R W : ℝ} (hR : 1 < R) {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P (ball 0 R)) (hP0 : P 0 = 0)
    (hp : Summable fun r => ‖iteratedDeriv r P 0 / r.factorial‖)
    (hW : ∑' r, ‖iteratedDeriv r P 0 / r.factorial‖ ≤ W)
    {a u Emaj : ℝ} {N μ j k : ℕ} (ha : 100 ≤ a) (hu : 0 ≤ u)
    (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ) (hΔ1 : (j : ℝ) / (2 * a) ≤ 2 / 25)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (hEmaj : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Ioo (-(π / 2)) (π / 2),
      edgeQuad u ((j : ℝ) / (2 * a)) r θ + (P (qEdge u ((j : ℝ) / (2 * a)) r θ)).re ≤ Emaj) :
    ‖multSlice a Φ N μ j k (multCoeff a P) ((u : ℂ) + I / 2)‖ ≤
      2000000 * π ^ 2 * (1 + W) * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
        Real.log (2 + a) * Real.exp (a * max Emaj (W - gammaK)) *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hW0 : 0 ≤ W := (tsum_nonneg fun _ => norm_nonneg _).trans hW
  have hm := summable_norm_multCoeff_wiener a (zero_lt_one.trans hR) hP hP0 hp
  have hmW : ∑' n : ℕ, ‖multCoeff a P n‖ ≤ Real.exp (a * W) := by
    have h := tsum_norm_multCoeff_wiener_le a (zero_lt_one.trans hR) hP hP0 hp hW
    rwa [abs_of_pos ha0] at h
  have hb : |((u : ℂ) + I / 2).im| ≤ 1 / 2 := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.div_ofNat_im, Complex.I_im, zero_add]
    norm_num
  set Eeff : ℝ := max Emaj (W - gammaK)
  set Kpt : ℝ := 1000000 * π ^ 2 * (1 + W) * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
    Real.log (2 + a) * Real.exp (a * Eeff) with hKpt
  have hL : 1 ≤ Real.log (2 + a) := one_le_log_two_add ha1
  have hu2 : 1 ≤ (1 + u) ^ 2 := by nlinarith
  have hKpt_nn : 0 ≤ Kpt := by dsimp [Kpt]; positivity
  have hmain := norm_multSlice_le_of_rhoMult_le ha hKpt_nn hN hN1 hμ j k hm hb hΦ
    (fun {ρB} hd {E J} hEJ => ?_)
  · exact hmain.trans (le_of_eq (by dsimp [Kpt]; ring))
  · rw [rhoMult_eq_c1_add_ge2 ha hN hN1 hμ j k hm hb hEJ hd]
    have hc1 := norm_rhoMultC1_le_wiener (k := k) hR hP hP0 hp hW ha hN1 hμ hu hΔ1 hEJ hEmaj hd
    have hc2 := norm_rhoMultGe2_le ha hN hN1 hμ j k hm hmW hb hEJ hd
    have hV_nn : 0 ≤ rhoV a E J := (rhoV_pos (by linarith) hEJ).le
    have hB_nn : 0 ≤ ρB E J := (rhoB_pos hEJ hd).le
    have hexp1 : Real.exp (a * Emaj) ≤ Real.exp (a * Eeff) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) ha0.le)
    have hexp2 : Real.exp (a * (W - gammaK)) ≤ Real.exp (a * Eeff) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) ha0.le)
    have hUL : 1 ≤ (1 + u) ^ 2 * Real.log (2 + a) := by nlinarith
    have hQ_nn : 0 ≤ (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 * Real.log (2 + a) *
        Real.exp (a * Eeff) * (rhoV a E J + ρB E J) := by positivity
    have h1' : ‖rhoMultC1 a N μ j k (multCoeff a P) ((u : ℂ) + I / 2) E J‖ ≤
        576 * π ^ 2 * (896 * W + 1536) *
          ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 * Real.log (2 + a) *
            Real.exp (a * Eeff) * (rhoV a E J + ρB E J)) := by
      refine hc1.trans ?_
      have hfac : 0 ≤ 576 * π ^ 2 * (896 * W + 1536) * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
          (1 + u) ^ 2 * Real.log (2 + a) := by positivity
      calc 576 * π ^ 2 * (896 * W + 1536) * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
            Real.log (2 + a) * Real.exp (a * Emaj) * (rhoV a E J + ρB E J)
          ≤ 576 * π ^ 2 * (896 * W + 1536) * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
            Real.log (2 + a) * Real.exp (a * Eeff) * (rhoV a E J + ρB E J) := by gcongr
        _ = _ := by ring
    have h2' : ‖rhoMultGe2 a N μ j k (multCoeff a P) ((u : ℂ) + I / 2) E J‖ ≤
        204800 * π ^ 2 / 3 *
          ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 * Real.log (2 + a) *
            Real.exp (a * Eeff) * (rhoV a E J + ρB E J)) := by
      refine hc2.trans ?_
      calc 204800 * π ^ 2 / 3 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.exp (a * (W - gammaK)) *
            (rhoV a E J + ρB E J)
          ≤ 204800 * π ^ 2 / 3 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.exp (a * Eeff) *
            (rhoV a E J + ρB E J) := by gcongr
        _ = 204800 * π ^ 2 / 3 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * 1 *
            Real.exp (a * Eeff) * (rhoV a E J + ρB E J) := by ring
        _ ≤ 204800 * π ^ 2 / 3 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
            ((1 + u) ^ 2 * Real.log (2 + a)) * Real.exp (a * Eeff) * (rhoV a E J + ρB E J) := by
            gcongr
        _ = _ := by ring
    have hcoef : 576 * π ^ 2 * (896 * W + 1536) + 204800 * π ^ 2 / 3 ≤
        1000000 * π ^ 2 * (1 + W) := by
      have hpi2 : 0 ≤ π ^ 2 := sq_nonneg π
      nlinarith
    calc ‖rhoMultC1 a N μ j k (multCoeff a P) ((u : ℂ) + I / 2) E J +
            rhoMultGe2 a N μ j k (multCoeff a P) ((u : ℂ) + I / 2) E J‖
        ≤ ‖rhoMultC1 a N μ j k (multCoeff a P) ((u : ℂ) + I / 2) E J‖ +
          ‖rhoMultGe2 a N μ j k (multCoeff a P) ((u : ℂ) + I / 2) E J‖ := norm_add_le _ _
      _ ≤ (576 * π ^ 2 * (896 * W + 1536) + 204800 * π ^ 2 / 3) *
            ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 * Real.log (2 + a) *
              Real.exp (a * Eeff) * (rhoV a E J + ρB E J)) := by linarith
      _ ≤ (1000000 * π ^ 2 * (1 + W)) *
            ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 * Real.log (2 + a) *
              Real.exp (a * Eeff) * (rhoV a E J + ρB E J)) :=
          mul_le_mul_of_nonneg_right hcoef hQ_nn
      _ = Kpt * (rhoV a E J + ρB E J) := by dsimp [Kpt]; ring

/-- **`isl:eq-H15` (Wiener-algebra strip-edge bound, exact `eRawOf` form).** -/
theorem spinZ_eqH15_wiener_eRaw {R W : ℝ} (hR : 1 < R) {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P (ball 0 R)) (hP0 : P 0 = 0)
    (hp : Summable fun r => ‖iteratedDeriv r P 0 / r.factorial‖)
    (hW : ∑' r, ‖iteratedDeriv r P 0 / r.factorial‖ ≤ W)
    {a u : ℝ} {N μ j k : ℕ} (ha : 100 ≤ a) (hu : 0 ≤ u)
    (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ) (hΔ1 : (j : ℝ) / (2 * a) ≤ 2 / 25)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    ‖multSlice a Φ N μ j k (multCoeff a P) ((u : ℂ) + I / 2)‖ ≤
      2000000 * π ^ 2 * (1 + W) * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
        Real.log (2 + a) * Real.exp (a * max (eRawOf P u ((j : ℝ) / (2 * a))) (W - gammaK)) *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  have hW0 : 0 ≤ W := (tsum_nonneg fun _ => norm_nonneg _).trans hW
  have hPW : ∀ q : ℂ, ‖q‖ ≤ 1 → (P q).re ≤ W := fun q hq => by
    calc (P q).re ≤ ‖P q‖ := Complex.re_le_norm _
      _ ≤ W * ‖q‖ := norm_wiener_le hR hP hP0 hp hW hq
      _ ≤ W * 1 := mul_le_mul_of_nonneg_left hq hW0
      _ = W := mul_one _
  exact spinZ_eqH15_wiener hR hP hP0 hp hW ha hu hN hN1 hμ hΔ1 hΦ
    (fun r hr θ hθ => le_eRawOf hu (by positivity) (by linarith) hPW hr hθ.1 hθ.2)

/-- **`eq:K14` (`spinnotes:K1`(2), abstract `P4Data` majorant form):**
for `S : P4Data` with `‖S.w‖ < 1`, `‖S.qs‖ ≤ 1`, multiplier `M_4 = exp(a Δ S.P)` with
`Δ = j / (2a) ≤ 2/25`, and any edge majorant `Emaj` of
`edgeQuad u Δ r θ + Re(Δ * S.P (qEdge u Δ r θ))`,
`‖multSlice a Φ N μ j k (multCoeff (a * Δ) S.P) (u + i/2)‖ ≤
  2000000 π² (1 + Δ S.W) N² μ a² (1 + u)² log(2 + a) exp(a * max Emaj (Δ S.W - γ)) M[Φ]`. -/
theorem spinZ_eqK14_majorant (S : P4Data) (hw : ‖S.w‖ < 1) (hqs : ‖S.qs‖ ≤ 1)
    {a u Emaj : ℝ} {N μ j k : ℕ} (ha : 100 ≤ a) (hu : 0 ≤ u)
    (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ) (hΔ1 : (j : ℝ) / (2 * a) ≤ 2 / 25)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (hEmaj : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Ioo (-(π / 2)) (π / 2),
      edgeQuad u ((j : ℝ) / (2 * a)) r θ +
        ((((j : ℝ) / (2 * a) : ℝ) : ℂ) * S.P (qEdge u ((j : ℝ) / (2 * a)) r θ)).re ≤ Emaj) :
    let Δ : ℝ := (j : ℝ) / (2 * a)
    ‖multSlice a Φ N μ j k (multCoeff (a * Δ) S.P) ((u : ℂ) + I / 2)‖ ≤
      2000000 * π ^ 2 * (1 + Δ * S.W) * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
        Real.log (2 + a) * Real.exp (a * max Emaj (Δ * S.W - gammaK)) *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  intro Δ
  have hΔ0 : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hR : (1 : ℝ) < 2 / (1 + ‖S.w‖) := one_lt_p4_radius hw
  have hP : DifferentiableOn ℂ (fun q => (Δ : ℂ) * S.P q) (ball 0 (2 / (1 + ‖S.w‖))) :=
    (S.differentiableOn_P hw).const_mul (Δ : ℂ)
  have hP0 : (Δ : ℂ) * S.P 0 = 0 := by simp [P4Data.P]
  obtain ⟨hp, hW⟩ := S.summable_and_tsum_norm_scaled_le hw hqs hΔ0
  have hres := spinZ_eqH15_wiener (k := k) hR hP hP0 hp hW ha hu hN hN1 hμ hΔ1 hΦ hEmaj
  have hmc : multCoeff a (fun q => (Δ : ℂ) * S.P q) = multCoeff (a * Δ) S.P :=
    funext (multCoeff_const_mul a Δ S.P)
  rwa [hmc] at hres

/-- **`eq:K14` (`spinnotes:K1`(2), exact `E_eff^*` form for abstract `S : P4Data`):**
for `S : P4Data` with `‖S.w‖ < 1`, `‖S.qs‖ ≤ 1`, `Δ = j / (2a) ≤ 2/25`, and
`E_eff^* = max (eRawOf (Δ * S.P) u Δ) (Δ * S.W - γ)`:
`‖multSlice a Φ N μ j k (multCoeff (a * Δ) S.P) (u + i/2)‖ ≤
  2000000 π² (1 + Δ S.W) N² μ a² (1 + u)² log(2 + a) exp(a * E_eff^*) M[Φ]`. -/
theorem spinZ_eqK14 (S : P4Data) (hw : ‖S.w‖ < 1) (hqs : ‖S.qs‖ ≤ 1)
    {a u : ℝ} {N μ j k : ℕ} (ha : 100 ≤ a) (hu : 0 ≤ u)
    (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ) (hΔ1 : (j : ℝ) / (2 * a) ≤ 2 / 25)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    let Δ : ℝ := (j : ℝ) / (2 * a)
    let Eeff : ℝ := max (eRawOf (fun q => (Δ : ℂ) * S.P q) u Δ) (Δ * S.W - gammaK)
    ‖multSlice a Φ N μ j k (multCoeff (a * Δ) S.P) ((u : ℂ) + I / 2)‖ ≤
      2000000 * π ^ 2 * (1 + Δ * S.W) * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
        Real.log (2 + a) * Real.exp (a * Eeff) *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  intro Δ Eeff
  have hΔ0 : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hR : (1 : ℝ) < 2 / (1 + ‖S.w‖) := one_lt_p4_radius hw
  have hP : DifferentiableOn ℂ (fun q => (Δ : ℂ) * S.P q) (ball 0 (2 / (1 + ‖S.w‖))) :=
    (S.differentiableOn_P hw).const_mul (Δ : ℂ)
  have hP0 : (Δ : ℂ) * S.P 0 = 0 := by simp [P4Data.P]
  obtain ⟨hp, hW⟩ := S.summable_and_tsum_norm_scaled_le hw hqs hΔ0
  have hres := spinZ_eqH15_wiener_eRaw (k := k) hR hP hP0 hp hW ha hu hN hN1 hμ hΔ1 hΦ
  have hmc : multCoeff a (fun q => (Δ : ℂ) * S.P q) = multCoeff (a * Δ) S.P :=
    funext (multCoeff_const_mul a Δ S.P)
  rwa [hmc] at hres

/-- **`eq:K14` (`spinnotes:K1`(2), paper prefactor form):**
under linear edge Wiener growth `S.W ≤ C_W (1 + u)` (satisfied by `W_4(-i/s) = O(1 + u)`),
there is a constant `C_4 > 0` depending only on `C_W` such that for all `a ≥ 100`, `u ≥ 0`,
`6 ∣ N`, `1 ≤ N`, `1 ≤ μ`, `Δ = j / (2a) ≤ 2/25` (in particular `Δ ∈ (0, 5 × 10⁻⁵]`), `k : ℕ`,
`Φ ∈ SpinTestClass a`, and `S : P4Data` with `‖S.w‖ < 1`, `‖S.qs‖ ≤ 1`, `S.W ≤ C_W (1 + u)`:
`‖F^{(M_4, k)}_{Φ, j}(u + i/2)‖ ≤ C_4 N² μ a³ (1 + u)⁴ log(2 + a) exp(a E_eff^*) M[Φ]`. -/
theorem spinZ_eqK14_paper {CW : ℝ} (hCW : 0 ≤ CW) :
    ∃ C4 : ℝ, 0 < C4 ∧
      ∀ {a u : ℝ} {N μ j k : ℕ} {Φ : ℝ × ℝ → ℝ} {S : P4Data},
        100 ≤ a → 0 ≤ u → 6 ∣ N → 1 ≤ N → 1 ≤ μ → (j : ℝ) / (2 * a) ≤ 2 / 25 →
        SpinTestClass a Φ → ‖S.w‖ < 1 → ‖S.qs‖ ≤ 1 → S.W ≤ CW * (1 + u) →
        let Δ : ℝ := (j : ℝ) / (2 * a)
        let Eeff : ℝ := max (eRawOf (fun q => (Δ : ℂ) * S.P q) u Δ) (Δ * S.W - gammaK)
        ‖multSlice a Φ N μ j k (multCoeff (a * Δ) S.P) ((u : ℂ) + I / 2)‖ ≤
          C4 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 3 * (1 + u) ^ 4 * Real.log (2 + a) *
            Real.exp (a * Eeff) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  refine ⟨2000000 * π ^ 2 * (1 + CW), by positivity,
    fun {a u N μ j k Φ S} ha hu hN hN1 hμ hΔ1 hΦ hw hqs hSW => ?_⟩
  intro Δ Eeff
  have h1 := spinZ_eqK14 (k := k) S hw hqs ha hu hN hN1 hμ hΔ1 hΦ
  refine h1.trans ?_
  have hSW_nn : 0 ≤ S.W := (tsum_nonneg fun _ => norm_nonneg _).trans
    (S.tsum_norm_taylorCoeff_le_W hw hqs)
  have hΔ0 : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hΔle1 : Δ ≤ 1 := by dsimp [Δ]; linarith
  have h1u : 1 ≤ 1 + u := by linarith
  have h1W : 1 + Δ * S.W ≤ (1 + CW) * (1 + u) := by
    have h2 : Δ * S.W ≤ 1 * (CW * (1 + u)) := mul_le_mul hΔle1 hSW hSW_nn zero_le_one
    nlinarith
  have ha23 : a ^ 2 ≤ a ^ 3 := by nlinarith
  have hu34 : (1 + u) * (1 + u) ^ 2 ≤ (1 + u) ^ 4 := by
    calc (1 + u) * (1 + u) ^ 2 = (1 + u) ^ 3 * 1 := by ring
      _ ≤ (1 + u) ^ 3 * (1 + u) := by gcongr
      _ = (1 + u) ^ 4 := by ring
  have hmu_nn : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
    integral_nonneg fun _ => abs_nonneg _
  have hL_nn : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith)
  have hcore : (1 + Δ * S.W) * a ^ 2 * (1 + u) ^ 2 ≤ (1 + CW) * a ^ 3 * (1 + u) ^ 4 := by
    calc (1 + Δ * S.W) * a ^ 2 * (1 + u) ^ 2
        ≤ ((1 + CW) * (1 + u)) * a ^ 3 * (1 + u) ^ 2 := by gcongr
      _ = (1 + CW) * a ^ 3 * ((1 + u) * (1 + u) ^ 2) := by ring
      _ ≤ (1 + CW) * a ^ 3 * (1 + u) ^ 4 := by gcongr
  have hrest_nn : 0 ≤ 2000000 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * Real.log (2 + a) *
      Real.exp (a * Eeff) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by positivity
  calc 2000000 * π ^ 2 * (1 + Δ * S.W) * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
        Real.log (2 + a) * Real.exp (a * Eeff) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
      = ((1 + Δ * S.W) * a ^ 2 * (1 + u) ^ 2) *
          (2000000 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * Real.log (2 + a) *
            Real.exp (a * Eeff) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by ring
    _ ≤ ((1 + CW) * a ^ 3 * (1 + u) ^ 4) *
          (2000000 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * Real.log (2 + a) *
            Real.exp (a * Eeff) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) :=
        mul_le_mul_of_nonneg_right hcore hrest_nn
    _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqH6_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqH6_pairing

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.rhoMultC1_eq_K1M_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.rhoMultC1_eq_K1M_N

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqH15_wiener' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqH15_wiener

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqH15_wiener_eRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqH15_wiener_eRaw

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqK14_majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqK14_majorant

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqK14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqK14

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqK14_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqK14_paper

end FormalResearch.ModularBootstrap.Spin.SpinZ
