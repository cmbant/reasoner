module

public import FormalResearch.ModularBootstrap.Spin.SpinZK1Slit

/-!
# SPIN-Z: the multiplied slice for an abstract coefficient family (`spinnotes:K2`(1) generalised)

Paper II, `CFT/modular_bootstrap/paper/spinning_integer_exact_slope.tex`, Lemma K.2 (`spinnotes:K2`)
(1) and Lemma K.4 (3) (`spinnotes:K4`): the multiplier `M(q; ζ) = exp(a c P(q; ζ))`, with
`P(q; ζ) = ∑_{r=1}^K g̃_r(ζ) q^r`, `c = c(Δ) ≥ 0` the spin-dependent scale (`c = Δ` for the
`Δ`-scaled box symbols, `c = 1` for the unscaled polynomial ones).

Everything that `SpinZK2` §3-§4 proves for the zero-slack family `P_{K,0}` uses the symbol only
through the following facts, packaged as `CoefSym K P gt W`: `P ζ = symbolP K (fun r => gt r ζ)`
(so `P(0; ζ) = 0`), holomorphy of the coefficients `gt r` on `{Re ζ > 0}`, continuity on
`{Re ζ ≥ 0} \ {±i}`, reality (`gt r (conj ζ) = conj (gt r ζ)`), and `W = ∑_r ‖gt r‖`.  This module proves, once, for any
such family and scale (`cs`, `0 ≤ cs`; the growth hypotheses on `W` enter only where stated):

* `coefSlice`: `F^{(M,k)}_{Φ,j}(b) = ∑' n, m_n(ζ_{b_t}(b)) H^{(8,N,μ)}_{Φ,j+k+n}(b)` and its growth
  (`norm_coefSlice_le`), evenness, real symmetry, holomorphy and boundary limits;
* `eq:K14` in majorant and paper form (`coefEdge_eqK14_majorant`, `coefEdge_eqK14_paper`) and the
  interior inversion (`coefSlice_inversion`, `isl:eq-H28`);
* `eq:K15` with the radius-2 tail (`coefSlit_radius_two_bound`, `coefSlit_gn_envelope_bound`,
  `coef_eqK15_witness`, `coef_eqK15_norm_witness`, `coef_eqK15_of_cauchy`);
* the inversion cost at `|q| = 3/2` from `W = O(‖ζ‖²)` (`coef_inversion_cost`).

`SpinZK2` derives its `P_{K,0}` statements (same names) from these with `P = pk0P K d coef`,
`gt = pk0TildeG K d coef`, `W = pk0W K d coef`, `cs = id`; `SpinZL6CircleCoef` uses them for the
circle-bound interface `BoxRows`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Finset Metric
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.PoissonJensen

/-! ### Section 1: the abstract coefficient family -/

/-- The abstract symbol family: `P ζ = ∑_{r=1}^K gt r ζ q^r`, with `gt r` holomorphic on
`{Re ζ > 0}`, continuous on `{Re ζ ≥ 0} \ {±i}`, real (`gt r (conj ζ) = conj (gt r ζ)` on
`Re ζ ≥ 0`), and Wiener norm `W ζ = ∑_{r=1}^K ‖gt r ζ‖`. -/
structure CoefSym (K : ℕ) (P : ℂ → ℂ → ℂ) (gt : ℕ → ℂ → ℂ) (W : ℂ → ℝ) : Prop where
  one_le : 1 ≤ K
  eq : ∀ ζ, P ζ = symbolP K (fun r => gt r ζ)
  diff : ∀ r, DifferentiableOn ℂ (gt r) {ζ : ℂ | 0 < ζ.re}
  cont : ∀ r, ContinuousOn (gt r) ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I})
  conj : ∀ r {ζ : ℂ}, 0 ≤ ζ.re → gt r (starRingEnd ℂ ζ) = starRingEnd ℂ (gt r ζ)
  W_def : ∀ ζ, W ζ = ∑ r ∈ Finset.Icc 1 K, ‖gt r ζ‖

variable {K : ℕ} {P : ℂ → ℂ → ℂ} {gt : ℕ → ℂ → ℂ} {W : ℂ → ℝ} {cs : ℝ → ℝ}

lemma CoefSym.W_nonneg (hs : CoefSym K P gt W) (ζ : ℂ) : 0 ≤ W ζ := by
  rw [hs.W_def]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma CoefSym.zero (hs : CoefSym K P gt W) (ζ : ℂ) : P ζ 0 = 0 := by
  rw [hs.eq ζ]
  unfold symbolP
  refine Finset.sum_eq_zero fun r hr => ?_
  have hr0 : r ≠ 0 := by have := (Finset.mem_Icc.mp hr).1; omega
  rw [zero_pow hr0, mul_zero]

lemma CoefSym.differentiable (hs : CoefSym K P gt W) (ζ : ℂ) : Differentiable ℂ (P ζ) := by
  rw [hs.eq ζ]; exact differentiable_symbolP K _

private lemma tendsto_finset_sum_coef {ι α E : Type*} [NormedAddCommGroup E] {l : Filter α}
    (s : Finset ι) (f : ι → α → E) (a : ι → E)
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-! ### Section 2: the multiplied slice -/

/-- The `P`-multiplied `(N, μ)`-step slice on `slitStrip bt` with scale `cs`:
`F^{(M, k)}_{Φ, j}(b) = ∑' n, m_n(ζ_{b_t}(b)) * H^{(8, N, μ)}_{Φ, j + k + n}(b)`,
`m_n = multCoeff (a cs(Δ)) (P ζ)`, `Δ = j/(2a)`. -/
noncomputable def coefSlice (P : ℂ → ℂ → ℂ) (cs : ℝ → ℝ) (bt a : ℝ) (Φ : ℝ × ℝ → ℝ)
    (N μ j k : ℕ) (b : ℂ) : ℂ :=
  multSlice a Φ N μ j k (multCoeff (a * cs ((j : ℝ) / (2 * a))) (P (zetaB (aOfBt bt) b))) b

/-- `coefSlice` evaluated on the upper slit edge `x > bt`. -/
noncomputable def coefSlitSlice (P : ℂ → ℂ → ℂ) (cs : ℝ → ℝ) (bt a : ℝ) (Φ : ℝ × ℝ → ℝ)
    (N μ j k : ℕ) (x : ℝ) : ℂ :=
  multSlice a Φ N μ j k (multCoeff (a * cs ((j : ℝ) / (2 * a))) (P (-Complex.I * (slitV bt x : ℂ)))) (x : ℂ)

lemma coef_summable_and_tsum_norm_multCoeff (hs : CoefSym K P gt W)
    (c : ℝ) (ζ : ℂ) :
    Summable (fun n : ℕ => ‖multCoeff c (P ζ) n‖) ∧
    ∑' n : ℕ, ‖multCoeff c (P ζ) n‖ ≤ Real.exp (|c| * W ζ) := by
  have heq : P ζ = symbolP K (fun r => gt r ζ) :=
    hs.eq ζ
  rw [heq, hs.W_def]
  exact summable_and_tsum_norm_multCoeff_symbolP_le c K (fun r => gt r ζ)

/-- **Vertical end-cap / global growth of `coefSlice` on `slitStrip bt`** (`spinnotes:K2`(1)):
`‖F^{(M_{K,0}, k)}_{Φ, j}(b)‖ ≤ 204800 π² N² μ a² M[Φ] exp(a Δ C_W (1 + |Re b|))`. -/
theorem norm_coefSlice_le (hs : CoefSym K P gt W)
    (hcs : ∀ Δ : ℝ, 0 ≤ Δ → 0 ≤ cs Δ)
    (hWz : ∃ C : ℝ, 0 < C ∧ ∀ {bt : ℝ}, 0 < bt → ∀ {b : ℂ}, b ∈ slitStrip bt →
      W (zetaB (aOfBt bt) b) ≤ C * (1 + |b.re|)) :
    ∃ CW : ℝ, 0 < CW ∧ ∀ {bt a : ℝ}, 0 < bt → 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∀ {b : ℂ}, b ∈ slitStrip bt →
        ‖coefSlice P cs bt a Φ N μ j k b‖ ≤
          204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
            (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
            Real.exp (a * cs ((j : ℝ) / (2 * a)) * CW * (1 + |b.re|)) := by
  obtain ⟨CW, hCW_pos, hCW⟩ := hWz
  refine ⟨CW, hCW_pos, fun {bt a} hbt ha {N μ j k} hN hN1 hμ {Φ} hΦ {b} hb => ?_⟩
  set Δ : ℝ := cs ((j : ℝ) / (2 * a))
  set ζ : ℂ := zetaB (aOfBt bt) b
  set B : ℝ := 204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
    ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
  have hB_nn : 0 ≤ B := by
    have : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := integral_nonneg fun _ => abs_nonneg _
    dsimp [B]; positivity
  obtain ⟨hsum_m, htsum_m⟩ := coef_summable_and_tsum_norm_multCoeff hs (a * Δ) ζ
  have haΔ_nn : 0 ≤ a * Δ := by
    have := hcs _ (show (0:ℝ) ≤ (j : ℝ) / (2 * a) by have : 0 < a := by linarith
                                                     positivity)
    dsimp [Δ]; positivity
  have hsum_term : Summable fun n : ℕ =>
      ‖multCoeff (a * Δ) (P ζ) n * h8F a Φ N μ (j + k + n) b‖ :=
    (hsum_m.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_h8F_le_muPlus ha hN hN1 hμ (j + k + n) hb.1.le hΦ) (norm_nonneg _)
  have h1 : ‖coefSlice P cs bt a Φ N μ j k b‖ ≤
      ∑' n : ℕ, ‖multCoeff (a * Δ) (P ζ) n * h8F a Φ N μ (j + k + n) b‖ :=
    norm_tsum_le_tsum_norm hsum_term
  have h2 : ∑' n : ℕ, ‖multCoeff (a * Δ) (P ζ) n * h8F a Φ N μ (j + k + n) b‖ ≤
      ∑' n : ℕ, ‖multCoeff (a * Δ) (P ζ) n‖ * B :=
    hsum_term.tsum_le_tsum (fun n => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_h8F_le_muPlus ha hN hN1 hμ (j + k + n) hb.1.le hΦ) (norm_nonneg _))
      (hsum_m.mul_right B)
  rw [tsum_mul_right] at h2
  have hW_bd := hCW hbt hb
  have htsum_le : ∑' n : ℕ, ‖multCoeff (a * Δ) (P ζ) n‖ ≤
      Real.exp (a * Δ * CW * (1 + |b.re|)) := by
    refine htsum_m.trans (Real.exp_le_exp.mpr ?_)
    rw [abs_of_nonneg haΔ_nn, mul_assoc (a * Δ)]
    exact mul_le_mul_of_nonneg_left hW_bd haΔ_nn
  calc ‖coefSlice P cs bt a Φ N μ j k b‖
      ≤ (∑' n : ℕ, ‖multCoeff (a * Δ) (P ζ) n‖) * B := h1.trans h2
    _ ≤ Real.exp (a * Δ * CW * (1 + |b.re|)) * B := mul_le_mul_of_nonneg_right htsum_le hB_nn
    _ = B * Real.exp (a * Δ * CW * (1 + |b.re|)) := mul_comm _ _

/-- Evenness of `coefSlice` on `ℂ`. -/
theorem coefSlice_neg {bt a : ℝ} (ha : 2 ≤ a)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) {N : ℕ} (hN1 : 1 ≤ N) (μ j k : ℕ) (b : ℂ) :
    coefSlice P cs bt a Φ N μ j k (-b) = coefSlice P cs bt a Φ N μ j k b := by
  unfold coefSlice multSlice
  refine tsum_congr fun n => ?_
  rw [zetaB_neg, (spinZ_H8_strip ha hΦ hN1 μ (j + k + n)).2.2 b]

/-- Conjugation symmetry of `coefSlice` on `slitStrip bt`. -/
theorem coefSlice_conj (hs : CoefSym K P gt W) {bt a : ℝ}
    (hbt : 0 < bt) (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ) {b : ℂ} (hb : b ∈ slitStrip bt) :
    coefSlice P cs bt a Φ N μ j k (starRingEnd ℂ b) =
      starRingEnd ℂ (coefSlice P cs bt a Φ N μ j k b) := by
  unfold coefSlice multSlice
  have hζ_re : 0 < (zetaB (aOfBt bt) b).re := zetaB_re_pos hbt hb
  rw [zetaB_conj (sub_sinh_sq_mem_slitPlane hbt hb), Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  rw [map_mul, h8F_conj a Φ N μ (j + k + n) b]
  congr 1
  have heq1 : P (starRingEnd ℂ (zetaB (aOfBt bt) b)) =
      symbolP K (fun r => gt r (starRingEnd ℂ (zetaB (aOfBt bt) b))) :=
    hs.eq _
  have heq2 : P (zetaB (aOfBt bt) b) =
      symbolP K (fun r => gt r (zetaB (aOfBt bt) b)) :=
    hs.eq _
  rw [heq1, heq2, ← conj_multCoeff_symbolP]
  congr 2
  ext r
  exact hs.conj r hζ_re.le

lemma multCoeff_coefP_differentiableOn (hs : CoefSym K P gt W)
    (c : ℝ) (n : ℕ) :
    DifferentiableOn ℂ (fun ζ => multCoeff c (P ζ) n) {ζ : ℂ | 0 < ζ.re} := by
  have heq : (fun ζ => multCoeff c (P ζ) n) =
      fun ζ => multCoeff c (symbolP K (fun r => gt r ζ)) n := by
    ext ζ; congr 1; exact hs.eq ζ
  rw [heq]
  exact differentiableOn_multCoeff_symbolP c (fun r ζ => gt r ζ) K
    (fun r _ _ => hs.diff r) n

lemma multCoeff_coefP_continuousOn (hs : CoefSym K P gt W)
    (c : ℝ) (n : ℕ) :
    ContinuousOn (fun ζ => multCoeff c (P ζ) n)
      ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}) := by
  have heq : (fun ζ => multCoeff c (P ζ) n) =
      fun ζ => multCoeff c (symbolP K (fun r => gt r ζ)) n := by
    ext ζ; congr 1; exact hs.eq ζ
  rw [heq]
  exact continuousOn_multCoeff_symbolP c (fun r ζ => gt r ζ) K
    (fun r _ _ => hs.cont r) n

/-- Locally uniform Cauchy bound for `multCoeff c (P ζ) n` at radius `ρ = 2` near any
`ζ₀ ∈ {Re ζ ≥ 0} \ {±i}` (for uniform convergence and holomorphy / boundary limits). -/
lemma exists_local_cauchy_bound_coefP (hs : CoefSym K P gt W) (c : ℝ)
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ {ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 ≤ M ∧ ∀ ζ ∈ ({z : ℂ | 0 ≤ z.re} \ {-Complex.I, Complex.I}),
      ‖ζ - ζ₀‖ < δ → ∀ n : ℕ, ‖multCoeff c (P ζ) n‖ ≤ (1 / 2 : ℝ) ^ n * M := by
  have hW_cont : ContinuousWithinAt W ({z : ℂ | 0 ≤ z.re} \ {-Complex.I, Complex.I}) ζ₀ := by
    have hWeq : W = fun ζ => ∑ r ∈ Finset.Icc 1 K, ‖gt r ζ‖ := funext hs.W_def
    rw [hWeq]
    exact tendsto_finset_sum_coef _ _ _ fun r _ => (hs.cont r ζ₀ hζ₀).norm
  have hW_ev := hW_cont.eventually (Iio_mem_nhds (lt_add_one (W ζ₀)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hW_ev
  obtain ⟨δ, hδ_pos, hδ⟩ := hW_ev
  set W0 : ℝ := W ζ₀ + 1
  have hW0_nn : 0 ≤ W0 := by dsimp [W0]; linarith [hs.W_nonneg ζ₀]
  refine ⟨δ, Real.exp (|c| * ((2 : ℝ) ^ K * W0)), hδ_pos, (Real.exp_pos _).le,
    fun ζ hζ hdist n => ?_⟩
  have hW_le : W ζ ≤ W0 := (hδ (by rwa [dist_eq_norm]) hζ).le
  have hC : ‖multCoeff c (P ζ) n‖ ≤
      (2 : ℝ)⁻¹ ^ n * Real.exp (|c| * ((2 : ℝ) ^ K * W0)) := by
    have heq : P ζ = symbolP K (fun r => gt r ζ) :=
      hs.eq ζ
    rw [heq]
    -- Use `multCoeff_cauchy` on `q ↦ (c / |c|)` or `multCoeff_cauchy` directly for `|c|` / `c`
    have hbd : ∀ q : ℂ, ‖q‖ = 2 →
        ((c : ℂ) * symbolP K (fun r => gt r ζ) q).re ≤ |c| * ((2 : ℝ) ^ K * W0) := by
      intro q hq
      have hP : ‖symbolP K (fun r => gt r ζ) q‖ ≤ (2 : ℝ) ^ K * W0 := by
        unfold symbolP
        calc ‖∑ r ∈ Finset.Icc 1 K, gt r ζ * q ^ r‖
            ≤ ∑ r ∈ Finset.Icc 1 K, ‖gt r ζ * q ^ r‖ := norm_sum_le _ _
          _ ≤ ∑ r ∈ Finset.Icc 1 K, ‖gt r ζ‖ * (2 : ℝ) ^ K := by
              refine Finset.sum_le_sum fun r hr => ?_
              rw [norm_mul, norm_pow, hq]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ one_le_two (Finset.mem_Icc.mp hr).2) (norm_nonneg _)
          _ = (2 : ℝ) ^ K * W ζ := by rw [← Finset.sum_mul, mul_comm, hs.W_def]
          _ ≤ (2 : ℝ) ^ K * W0 := mul_le_mul_of_nonneg_left hW_le (by positivity)
      calc ((c : ℂ) * symbolP K (fun r => gt r ζ) q).re
          ≤ ‖(c : ℂ) * symbolP K (fun r => gt r ζ) q‖ := Complex.re_le_norm _
        _ = |c| * ‖symbolP K (fun r => gt r ζ) q‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |c| * ((2 : ℝ) ^ K * W0) := mul_le_mul_of_nonneg_left hP (abs_nonneg c)
    have hmc := multCoeff_cauchy (a := 1) zero_le_one
      (P := fun q => (c : ℂ) * symbolP K (fun r => gt r ζ) q)
      ((differentiable_const _).mul (differentiable_symbolP K _)) two_pos hbd n
    have hmc_eq : multCoeff 1 (fun q => (c : ℂ) * symbolP K (fun r => gt r ζ) q) n =
        multCoeff c (symbolP K (fun r => gt r ζ)) n := by
      unfold multCoeff; congr 3; ext q; simp
    rw [hmc_eq, one_mul] at hmc
    exact hmc
  simpa [one_div] using hC

/-- **Holomorphy of `coefSlice` on `slitStrip bt`** (`spinnotes:K2`(1)). -/
theorem coefSlice_differentiableOn (hs : CoefSym K P gt W)
    {bt a : ℝ} (hbt : 0 < bt) (ha : 100 ≤ a) {N μ j k : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N)
    (hμ : 1 ≤ μ) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    DifferentiableOn ℂ (coefSlice P cs bt a Φ N μ j k) (slitStrip bt) := by
  set Δ : ℝ := cs ((j : ℝ) / (2 * a))
  set B : ℝ := 204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
    ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
  have hB_nn : 0 ≤ B := by
    have : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := integral_nonneg fun _ => abs_nonneg _
    dsimp [B]; positivity
  intro b₀ hb₀
  set ζ₀ : ℂ := zetaB (aOfBt bt) b₀
  have hζ₀_re : 0 < ζ₀.re := zetaB_re_pos hbt hb₀
  have hζ₀_mem : ζ₀ ∈ {z : ℂ | 0 ≤ z.re} \ {-Complex.I, Complex.I} := by
    refine ⟨hζ₀_re.le, ?_⟩
    rintro (h | h) <;> (rw [h] at hζ₀_re; simp at hζ₀_re)
  obtain ⟨δ, M, hδ_pos, hM_nn, hbd⟩ := exists_local_cauchy_bound_coefP hs (a * Δ) hζ₀_mem
  have hζ_cont : ContinuousAt (zetaB (aOfBt bt)) b₀ := (zetaB_differentiableAt_slit hbt hb₀).continuousAt
  have hev_slit : ∀ᶠ b in 𝓝 b₀, b ∈ slitStrip bt := (isOpen_slitStrip bt).mem_nhds hb₀
  have hball_ev : ∀ᶠ b in 𝓝 b₀, b ∈ slitStrip bt ∧ zetaB (aOfBt bt) b ∈ Metric.ball ζ₀ δ :=
    hev_slit.and (hζ_cont.tendsto.eventually (Metric.ball_mem_nhds ζ₀ hδ_pos))
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hball_ev
  have hterm_diff : ∀ n : ℕ, DifferentiableOn ℂ
      (fun b => multCoeff (a * Δ) (P (zetaB (aOfBt bt) b)) n *
        h8F a Φ N μ (j + k + n) b) (Metric.ball b₀ ε) := fun n => by
    intro b hb
    have hb_slit : b ∈ slitStrip bt := (hε (Metric.mem_ball.mp hb)).1
    have h1 : DifferentiableAt ℂ (fun w => multCoeff (a * Δ) (P (zetaB (aOfBt bt) w)) n) b :=
      ((multCoeff_coefP_differentiableOn hs (a * Δ) n).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (zetaB_re_pos hbt hb_slit))).comp
        b (zetaB_differentiableAt_slit hbt hb_slit)
    have h2 : DifferentiableAt ℂ (h8F a Φ N μ (j + k + n)) b :=
      (spinZ_H8_strip (by linarith) hΦ hN1 μ (j + k + n)).1.differentiableAt
        ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds hb_slit.1)
    exact (h1.mul h2).differentiableWithinAt
  have hbound : ∀ n : ℕ, ∀ b ∈ Metric.ball b₀ ε,
      ‖multCoeff (a * Δ) (P (zetaB (aOfBt bt) b)) n *
        h8F a Φ N μ (j + k + n) b‖ ≤ (1 / 2 : ℝ) ^ n * (M * B) := by
    intro n b hb
    have ⟨hstrip, hball⟩ := hε (Metric.mem_ball.mp hb)
    have hdist : ‖zetaB (aOfBt bt) b - ζ₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hball
    have hζ_re : 0 < (zetaB (aOfBt bt) b).re := zetaB_re_pos hbt hstrip
    have hζ_mem : zetaB (aOfBt bt) b ∈ {z : ℂ | 0 ≤ z.re} \ {-Complex.I, Complex.I} := by
      refine ⟨hζ_re.le, ?_⟩
      rintro (h | h) <;> (rw [h] at hζ_re; simp at hζ_re)
    rw [norm_mul]
    calc ‖multCoeff (a * Δ) (P (zetaB (aOfBt bt) b)) n‖ * ‖h8F a Φ N μ (j + k + n) b‖
        ≤ ((1 / 2 : ℝ) ^ n * M) * B :=
          mul_le_mul (hbd _ hζ_mem hdist n)
            (norm_h8F_le_muPlus ha hN hN1 hμ (j + k + n) hstrip.1.le hΦ) (norm_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) ^ n * (M * B) := by ring
  have hsum_u : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n * (M * B)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hdiff_ball : DifferentiableOn ℂ (coefSlice P cs bt a Φ N μ j k) (Metric.ball b₀ ε) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hsum_u hterm_diff isOpen_ball hbound
  exact (hdiff_ball.differentiableAt (Metric.ball_mem_nhds b₀ hε_pos)).differentiableWithinAt

/-- Boundary convergence of `coefSlice` along `quarterStrip` whenever `zetaB` converges to
`ζ₀ ∈ {Re ζ ≥ 0} \ {±i}`. -/
lemma coefSlice_tendsto_of_zetaB (hs : CoefSym K P gt W)
    {bt a : ℝ} (hbt : 0 < bt) (ha : 100 ≤ a) {N μ j k : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N)
    (hμ : 1 ≤ μ) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    {b₀ ζ₀ : ℂ} (hb₀_im : |b₀.im| ≤ 1 / 2)
    (hζ₀ : ζ₀ ∈ {z : ℂ | 0 ≤ z.re} \ {-Complex.I, Complex.I})
    (hζ_lim : Tendsto (zetaB (aOfBt bt)) (𝓝[quarterStrip] b₀) (𝓝 ζ₀)) :
    Tendsto (coefSlice P cs bt a Φ N μ j k) (𝓝[quarterStrip] b₀)
      (𝓝 (multSlice a Φ N μ j k (multCoeff (a * cs ((j : ℝ) / (2 * a))) (P ζ₀)) b₀)) := by
  set Δ : ℝ := cs ((j : ℝ) / (2 * a))
  set U : Set ℂ := {z : ℂ | 0 ≤ z.re} \ {-Complex.I, Complex.I}
  set B : ℝ := 204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
    ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
  have hB_nn : 0 ≤ B := by
    have : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := integral_nonneg fun _ => abs_nonneg _
    dsimp [B]; positivity
  obtain ⟨δ, M, hδ_pos, hM_nn, hbd⟩ := exists_local_cauchy_bound_coefP hs (a * Δ) hζ₀
  have hsum_u : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n * (M * B)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hζ_within : Tendsto (zetaB (aOfBt bt)) (𝓝[quarterStrip] b₀) (𝓝[U] ζ₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hζ_lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have hre := zetaB_re_pos hbt (slitStrip_of_quarter hb)
    refine ⟨hre.le, ?_⟩
    rintro (h | h) <;> (rw [h] at hre; simp at hre)
  have hb_strip : Tendsto id (𝓝[quarterStrip] b₀) (𝓝[{b : ℂ | |b.im| ≤ 1 / 2}] b₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    show |b.im| ≤ 1 / 2
    rw [abs_of_pos hb.2.1]; exact hb.2.2.le
  unfold coefSlice multSlice
  refine tendsto_tsum_of_dominated_convergence hsum_u (fun n => ?_) ?_
  · have h1 := ((multCoeff_coefP_continuousOn hs (a * Δ) n ζ₀ hζ₀).tendsto).comp hζ_within
    have h2 := ((h8F_continuousOn_strip (by linarith) hΦ hN1 μ (j + k + n) b₀ hb₀_im).tendsto).comp
      hb_strip
    exact h1.mul h2
  · have hball : ∀ᶠ b in 𝓝[quarterStrip] b₀, zetaB (aOfBt bt) b ∈ Metric.ball ζ₀ δ :=
      hζ_lim.eventually (Metric.ball_mem_nhds ζ₀ hδ_pos)
    filter_upwards [self_mem_nhdsWithin, hball] with b hb hball_b n
    have hre := zetaB_re_pos hbt (slitStrip_of_quarter hb)
    have hmem : zetaB (aOfBt bt) b ∈ U := by
      refine ⟨hre.le, ?_⟩
      rintro (h | h) <;> (rw [h] at hre; simp at hre)
    have hdist : ‖zetaB (aOfBt bt) b - ζ₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hball_b
    have hb_im : |b.im| ≤ 1 / 2 := by rw [abs_of_pos hb.2.1]; exact hb.2.2.le
    rw [norm_mul]
    calc ‖multCoeff (a * Δ) (P (zetaB (aOfBt bt) b)) n‖ * ‖h8F a Φ N μ (j + k + n) b‖
        ≤ ((1 / 2 : ℝ) ^ n * M) * B :=
          mul_le_mul (hbd _ hmem hdist n)
            (norm_h8F_le_muPlus ha hN hN1 hμ (j + k + n) hb_im hΦ) (norm_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) ^ n * (M * B) := by ring

/-- Taylor-coefficient summability and exact Wiener-norm bound for `Δ * P ζ`. -/
lemma coefP_taylorCoeff_summable_and_tsum_le (hs : CoefSym K P gt W)
    (ζ : ℂ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Summable (fun r : ℕ => ‖iteratedDeriv r (fun q => (Δ : ℂ) * P ζ q) 0 / r.factorial‖) ∧
    (∑' r : ℕ, ‖iteratedDeriv r (fun q => (Δ : ℂ) * P ζ q) 0 / r.factorial‖) ≤
      Δ * W ζ := by
  have heq : (fun q => (Δ : ℂ) * P ζ q) =
      symbolP K (fun r => (Δ : ℂ) * gt r ζ) := by
    ext q; rw [hs.eq]; unfold symbolP; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [heq]
  have hterm : ∀ r : ℕ,
      ‖iteratedDeriv r (symbolP K (fun m => (Δ : ℂ) * gt m ζ)) 0 / r.factorial‖ =
        if r ∈ Finset.Icc 1 K then Δ * ‖gt r ζ‖ else 0 := by
    intro r
    by_cases hr : r ≤ K
    · rw [iteratedDeriv_symbolP_zero K _ hr]
      by_cases hr0 : r = 0
      · subst hr0; simp
      · have hmem : r ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hr0, hr⟩
        have hfac : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos r).ne'
        simp only [hr0, ↓reduceIte, hmem, mul_div_cancel_right₀ _ hfac, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hΔ]
    · push Not at hr
      have hnot : r ∉ Finset.Icc 1 K := by simp only [Finset.mem_Icc, not_and_or]; right; omega
      simp only [hnot, ↓reduceIte]
      have hderiv0 : iteratedDeriv r (symbolP K (fun m => (Δ : ℂ) * gt m ζ)) 0 = 0 := by
        unfold symbolP
        rw [iteratedDeriv_fun_sum (fun m _ => by fun_prop)]
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
        have hmK : m ≤ K := (Finset.mem_Icc.mp hm).2
        simp [show r ≠ m by omega]
      rw [hderiv0, zero_div, norm_zero]
  simp_rw [hterm]
  have hsum : Summable (fun r : ℕ => if r ∈ Finset.Icc 1 K then Δ * ‖gt r ζ‖ else 0) :=
    summable_of_ne_finset_zero (s := Finset.Icc 1 K) fun r hr => by simp [hr]
  refine ⟨hsum, ?_⟩
  rw [tsum_eq_sum (s := Finset.Icc 1 K) (fun r hr => by simp [hr])]
  have h1 : ∑ r ∈ Finset.Icc 1 K, (if r ∈ Finset.Icc 1 K then Δ * ‖gt r ζ‖ else 0) =
      Δ * W ζ := by
    rw [hs.W_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r hr => by simp [hr]
  exact le_of_eq h1

/-- **`eq:K14` (`spinnotes:K2`(1), majorant form for the symbol `c(Δ) P`):**
with `c = cs Δ`, `Δ = j/(2a) ≤ 2/25`, directly matches `SpinZEnclosures.IsEdgeMaj` of the family
`c(Δ) P` (valid for all `Δ ≤ 2/25`, in particular `0 < Δ ≤ 0.0038`). -/
theorem coefEdge_eqK14_majorant (hs : CoefSym K P gt W)
    (hcs : ∀ Δ : ℝ, 0 ≤ Δ → 0 ≤ cs Δ)
    {a u Emaj : ℝ} {N μ j k : ℕ} (ha : 100 ≤ a) (hu : 0 ≤ u)
    (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ) (hΔ1 : (j : ℝ) / (2 * a) ≤ 2 / 25)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) {s : ℝ}
    (hEmaj : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Ioo (-(π / 2)) (π / 2),
      edgeQuad u ((j : ℝ) / (2 * a)) r θ +
        (((cs ((j : ℝ) / (2 * a)) : ℝ) : ℂ) *
          P (-Complex.I / (s : ℂ)) (qEdge u ((j : ℝ) / (2 * a)) r θ)).re ≤ Emaj) :
    let Δ : ℝ := cs ((j : ℝ) / (2 * a))
    let Wc : ℝ := Δ * W (-Complex.I / (s : ℂ))
    ‖multSlice a Φ N μ j k (multCoeff (a * Δ) (P (-Complex.I / (s : ℂ))))
        ((u : ℂ) + Complex.I / 2)‖ ≤
      2000000 * π ^ 2 * (1 + Wc) * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * (1 + u) ^ 2 *
        Real.log (2 + a) * Real.exp (a * max Emaj (Wc - gammaK)) *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  intro Δ Wc
  have ha0 : 0 < a := by linarith
  have hΔ0 : 0 ≤ Δ := hcs _ (by positivity)
  have hP : DifferentiableOn ℂ (fun q => (Δ : ℂ) * P (-Complex.I / (s : ℂ)) q)
      (Metric.ball 0 2) :=
    ((differentiable_const _).mul (hs.differentiable _)).differentiableOn
  have hP0 : (Δ : ℂ) * P (-Complex.I / (s : ℂ)) 0 = 0 := by
    rw [hs.zero, mul_zero]
  obtain ⟨hp, hW⟩ := coefP_taylorCoeff_summable_and_tsum_le hs (-Complex.I / (s : ℂ)) hΔ0
  have hres := spinZ_eqH15_wiener (k := k) one_lt_two hP hP0 hp hW ha hu hN hN1 hμ hΔ1 hΦ hEmaj
  have hmc : multCoeff a (fun q => (Δ : ℂ) * P (-Complex.I / (s : ℂ)) q) =
      multCoeff (a * Δ) (P (-Complex.I / (s : ℂ))) :=
    funext (multCoeff_const_mul a Δ _)
  rwa [hmc] at hres


/-- **Interior exact inversion of `M_{K, 0}` on `slitStrip bt`** (`spinnotes:K2`(1), `isl:eq-H28`):
`∑' k, m_k^{(-1)}(ζ_{b_t}(b)) * F^{(M_{K,0}, k)}_{Φ, j}(b) = H^{(8, N, μ)}_{Φ, j}(b)`. -/
theorem coefSlice_inversion (hs : CoefSym K P gt W)
    {bt a : ℝ} (ha : 100 ≤ a) {N μ j : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) {b : ℂ} (hb : |b.im| ≤ 1 / 2) :
    let Δ : ℝ := cs ((j : ℝ) / (2 * a))
    let ζ : ℂ := zetaB (aOfBt bt) b
    ∑' k : ℕ, multCoeff (-(a * Δ)) (P ζ) k *
        coefSlice P cs bt a Φ N μ j k b =
      h8F a Φ N μ j b := by
  intro Δ ζ
  have hinv := (coef_summable_and_tsum_norm_multCoeff hs (-(a * Δ)) ζ).1
  have hfwd := (coef_summable_and_tsum_norm_multCoeff hs (a * Δ) ζ).1
  have hB : ∀ m : ℕ, ‖h8F a Φ N μ (j + m) b‖ ≤
      204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
        ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := fun m =>
    norm_h8F_le_muPlus ha hN hN1 hμ (j + m) hb hΦ
  have h := multiplier_inversion_exp (a := a * Δ) (hs.differentiable ζ) hB hinv hfwd
  simpa [coefSlice, multSlice, Nat.add_assoc] using h


/-! ### Section 3: the weighted slit `L¹` bound `eq:K15` with the radius-2 tail -/


/-- Raw `n = 0` coefficient of `exp(c * P_{K, 0})` is `1` (`P_{K, 0}(0; ζ) = 0`). -/
lemma coef_multCoeff_zero (hs : CoefSym K P gt W) (c : ℝ) (ζ : ℂ) :
    multCoeff c (P ζ) 0 = 1 := by
  unfold multCoeff; simp [hs.zero]

/-- **Radius-2 bound on the slit** (`spinnotes:K2`(1)):
for `bt_lo > 0`, there is `C_2 > 0` such that for all `bt ≥ bt_lo`, `v ∈ (0, 1)`, and `‖q‖ = 2`:
`‖P (-i v) q‖ ≤ C_2 * (1 + slitX (aOfBt bt) v)`. -/
theorem coefSlit_radius_two_bound (hs : CoefSym K P gt W)
    (hWs : ∃ C : ℝ, 0 < C ∧ ∀ v ∈ Ico (0 : ℝ) 1, W (-Complex.I * (v : ℂ)) ≤ C * (1 + slitX 1 v))
    {bt_lo : ℝ} (hlo : 0 < bt_lo) :
    ∃ C_2 : ℝ, 0 < C_2 ∧ ∀ {bt : ℝ}, bt_lo ≤ bt → ∀ v ∈ Ioo (0 : ℝ) 1,
      ∀ q : ℂ, ‖q‖ = 2 →
        ‖P (-Complex.I * (v : ℂ)) q‖ ≤ C_2 * (1 + slitX (aOfBt bt) v) := by
  obtain ⟨CW, hCW_pos, hCW⟩ := hWs
  obtain ⟨C_comp, hCc1, hCc⟩ := one_add_slitX_one_le hlo
  refine ⟨(2 : ℝ) ^ K * CW * C_comp, by positivity, fun {bt} hbt v hv q hq => ?_⟩
  rw [hs.eq]
  unfold symbolP
  have hP : ‖∑ r ∈ Finset.Icc 1 K, gt r (-Complex.I * (v : ℂ)) * q ^ r‖ ≤
      (2 : ℝ) ^ K * W (-Complex.I * (v : ℂ)) := by
    calc ‖∑ r ∈ Finset.Icc 1 K, gt r (-Complex.I * (v : ℂ)) * q ^ r‖
        ≤ ∑ r ∈ Finset.Icc 1 K, ‖gt r (-Complex.I * (v : ℂ)) * q ^ r‖ :=
          norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.Icc 1 K, ‖gt r (-Complex.I * (v : ℂ))‖ * (2 : ℝ) ^ K := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [norm_mul, norm_pow, hq]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ one_le_two (Finset.mem_Icc.mp hr).2) (norm_nonneg _)
      _ = (2 : ℝ) ^ K * W (-Complex.I * (v : ℂ)) := by
          rw [← Finset.sum_mul, mul_comm, hs.W_def]
  calc ‖∑ r ∈ Finset.Icc 1 K, gt r (-Complex.I * (v : ℂ)) * q ^ r‖
      ≤ (2 : ℝ) ^ K * W (-Complex.I * (v : ℂ)) := hP
    _ ≤ (2 : ℝ) ^ K * (CW * (1 + slitX 1 v)) :=
        mul_le_mul_of_nonneg_left (hCW v ⟨hv.1.le, hv.2⟩) (by positivity)
    _ ≤ (2 : ℝ) ^ K * (CW * (C_comp * (1 + slitX (aOfBt bt) v))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hCc hbt v hv) hCW_pos.le) (by positivity)
    _ = (2 : ℝ) ^ K * CW * C_comp * (1 + slitX (aOfBt bt) v) := by ring

/-- Pointwise `g_n(x)` envelope bound for `P_{K, 0}` via the radius-2 tail (`spinnotes:K2`(1)),
feeding directly into `SpinZK1Slit.summable_and_tsum_slit_envelope_le` with
`M₁ = 4 * C_2` and `M₂ = 6144`. -/
lemma coefSlit_gn_envelope_bound (hs : CoefSym K P gt W)
    {C_2 a Δ σ x u₀ S_x : ℝ} {ζ : ℂ}
    (hC2_pos : 0 < C_2) (ha : 0 < a) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hx : 0 ≤ x)
    (hP_bd : ∀ q : ℂ, ‖q‖ = 2 → ‖P ζ q‖ ≤ C_2 * (1 + x))
    (hwit : ∀ n : ℕ, ‖multCoeff (a * σ) (P ζ) n‖ ≤
      Real.exp (a * (S_x + slitFx Δ x (u₀ + (n : ℝ) / a)))) (n : ℕ) :
    (1 + x)⁻¹ ^ 8 * ‖multCoeff (a * σ) (P ζ) n‖ *
        Real.exp (-a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x) ≤
      if n = 0 then 1
      else min 1 ((4 * C_2 * a / (n : ℝ)) ^ 2) + min 1 (6144 / (n : ℝ) ^ 4) := by
  have h1x_ge1 : 1 ≤ 1 + x := by linarith
  have h1x_pos : 0 < 1 + x := by linarith
  have hinv_le1 : (1 + x)⁻¹ ^ 8 ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h1x_ge1)
  have hbase : (1 + x)⁻¹ ^ 8 * ‖multCoeff (a * σ) (P ζ) n‖ *
      Real.exp (-a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x) ≤ (1 + x)⁻¹ ^ 8 := by
    have h1 := hwit n
    have h2 : ‖multCoeff (a * σ) (P ζ) n‖ *
        Real.exp (-a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x) ≤ 1 := by
      calc ‖multCoeff (a * σ) (P ζ) n‖ *
            Real.exp (-a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x)
          ≤ Real.exp (a * (S_x + slitFx Δ x (u₀ + (n : ℝ) / a))) *
            Real.exp (-a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp 0 := by rw [← Real.exp_add]; congr 1; ring
        _ = 1 := Real.exp_zero
    calc (1 + x)⁻¹ ^ 8 * ‖multCoeff (a * σ) (P ζ) n‖ *
          Real.exp (-a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x)
        = (1 + x)⁻¹ ^ 8 * (‖multCoeff (a * σ) (P ζ) n‖ *
          Real.exp (-a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x)) := by ring
      _ ≤ (1 + x)⁻¹ ^ 8 * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (1 + x)⁻¹ ^ 8 := mul_one _
  by_cases hn0 : n = 0
  · subst hn0; simp only [↓reduceIte]; exact hbase.trans hinv_le1
  · simp only [hn0, ↓reduceIte]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    -- From `n = 0` and `m_0 = 1`, we get `-slitFx Δ x u₀ ≤ S_x`
    have hS_ge : -slitFx Δ x u₀ ≤ S_x := by
      have h0 := hwit 0
      rw [coef_multCoeff_zero hs, norm_one, Nat.cast_zero, zero_div, add_zero,
        Real.one_le_exp_iff] at h0
      have hsum_nn : 0 ≤ S_x + slitFx Δ x u₀ := nonneg_of_mul_nonneg_right h0 ha
      linarith
    have hmin1_nn : 0 ≤ min 1 ((4 * C_2 * a / (n : ℝ)) ^ 2) := le_min zero_le_one (sq_nonneg _)
    have hmin2_nn : 0 ≤ min 1 (6144 / (n : ℝ) ^ 4) := le_min zero_le_one (by positivity)
    by_cases hrange : (n : ℝ) ≤ 4 * C_2 * a * (1 + x)
    · refine le_trans ?_ (le_add_of_nonneg_right hmin2_nn)
      refine le_min (hbase.trans hinv_le1) (hbase.trans ?_)
      have h1 : (n : ℝ) / (4 * C_2 * a) ≤ 1 + x :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      have h2 : ((n : ℝ) / (4 * C_2 * a)) ^ 2 ≤ (1 + x) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have h28 : (1 + x) ^ 2 ≤ (1 + x) ^ 8 := pow_le_pow_right₀ h1x_ge1 (by norm_num)
      have hinv : (1 + x)⁻¹ ^ 8 ≤ (4 * C_2 * a / (n : ℝ)) ^ 2 := by
        rw [inv_pow]
        have hrew : (4 * C_2 * a / (n : ℝ)) ^ 2 = (((n : ℝ) / (4 * C_2 * a)) ^ 2)⁻¹ := by
          rw [← inv_pow, inv_div]
        rw [hrew]
        exact inv_anti₀ (by positivity) (h2.trans h28)
      exact hinv
    · push Not at hrange
      refine le_trans ?_ (le_add_of_nonneg_left hmin1_nn)
      refine le_min (hbase.trans hinv_le1) ?_
      -- Cauchy bound at radius `ρ = 2`
      have hCauchy : ‖multCoeff (a * σ) (P ζ) n‖ ≤
          (2 : ℝ)⁻¹ ^ n * Real.exp (a * (C_2 * (1 + x))) := by
        have h1 := multCoeff_cauchy (a := a * σ) (by positivity)
          (hs.differentiable ζ) two_pos
          (fun q hq => (Complex.re_le_norm _).trans (hP_bd q hq)) n
        refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
        have : a * σ * (C_2 * (1 + x)) ≤ a * 1 * (C_2 * (1 + x)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ1 ha.le) (by positivity)
        linarith
      have h2_pow : (2 : ℝ)⁻¹ ^ n = Real.exp (-(n : ℝ) * Real.log 2) := by
        conv_lhs => rw [← Real.exp_log two_pos]
        rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
      have hexp_mon : -a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x ≤ 0 := by
        have hmono := slitFx_mono (Δ := Δ) (x := x) (show u₀ ≤ u₀ + (n : ℝ) / a by
          linarith [div_nonneg hn_pos.le ha.le])
        nlinarith
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hrate : -(n : ℝ) * Real.log 2 + a * (C_2 * (1 + x)) ≤ -((n : ℝ) / 4) := by
        have h1 : (n : ℝ) / 2 ≤ (n : ℝ) * Real.log 2 := by nlinarith
        have h2 : a * (C_2 * (1 + x)) ≤ (n : ℝ) / 4 := by linarith
        linarith
      set T : ℝ := (n : ℝ) / 4 with hT_def
      have hT_pos : 0 < T := by positivity
      have hexp_T : Real.exp (-T) ≤ 24 / T ^ 4 := by
        have hpow := Real.pow_div_factorial_le_exp T hT_pos.le 4
        have hfac4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
        rw [hfac4] at hpow
        rw [Real.exp_neg, le_div_iff₀ (by positivity)]
        have h2 := mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr (Real.exp_pos T).le)
        rw [mul_inv_cancel₀ (Real.exp_pos T).ne'] at h2
        have h3 : T ^ 4 / 24 * (Real.exp T)⁻¹ = (Real.exp T)⁻¹ * T ^ 4 / 24 := by ring
        rw [h3] at h2
        linarith
      have hfinal : Real.exp (-T) ≤ 6144 / (n : ℝ) ^ 4 := by
        refine hexp_T.trans (le_of_eq ?_)
        rw [hT_def]; field_simp [hn_pos.ne']; ring
      calc (1 + x)⁻¹ ^ 8 * ‖multCoeff (a * σ) (P ζ) n‖ *
            Real.exp (-a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x)
          ≤ 1 * ((2 : ℝ)⁻¹ ^ n * Real.exp (a * (C_2 * (1 + x)))) * 1 := by
            have h1 : (1 + x)⁻¹ ^ 8 * ‖multCoeff (a * σ) (P ζ) n‖ ≤
                1 * ((2 : ℝ)⁻¹ ^ n * Real.exp (a * (C_2 * (1 + x)))) :=
              mul_le_mul hinv_le1 hCauchy (norm_nonneg _) zero_le_one
            have h2 : Real.exp (-a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x) ≤ 1 :=
              Real.exp_le_one_iff.mpr hexp_mon
            exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        _ = Real.exp (-(n : ℝ) * Real.log 2 + a * (C_2 * (1 + x))) := by
            rw [one_mul, mul_one, h2_pow, ← Real.exp_add]
        _ ≤ Real.exp (-T) := Real.exp_le_exp.mpr hrate
        _ ≤ 6144 / (n : ℝ) ^ 4 := hfinal

lemma aestronglyMeasurable_coefSlitSlice (hs : CoefSym K P gt W)
    {bt a : ℝ} (hbt : 0 < bt) (ha : 100 ≤ a) {N μ j k : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N)
    (hμ : 1 ≤ μ) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    AEStronglyMeasurable (coefSlitSlice P cs bt a Φ N μ j k) (volume.restrict (Ioi bt)) := by
  set Δ : ℝ := (j : ℝ) / (2 * a)
  have hterm_cont : ∀ n : ℕ, ContinuousOn
      (fun x : ℝ => multCoeff (a * cs Δ) (P (-Complex.I * (slitV bt x : ℂ))) n *
        h8F a Φ N μ (j + k + n) (x : ℂ)) (Ioi bt) := by
    intro n
    have hmaps : MapsTo (fun x : ℝ => -Complex.I * ((slitV bt x : ℝ) : ℂ)) (Ioi bt)
        ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}) := by
      intro x hx
      have hv := slitV_mem_Ioo hbt hx
      refine ⟨by simp, ?_⟩
      rintro (h | h) <;> (have := congrArg Complex.im h; simp at this; linarith [hv.1, hv.2])
    have h1 : ContinuousOn
        (fun x : ℝ => multCoeff (a * cs Δ) (P (-Complex.I * (slitV bt x : ℂ))) n)
        (Ioi bt) :=
      (multCoeff_coefP_continuousOn hs (a * cs Δ) n).comp
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (slitV_continuousOn bt)))
        hmaps
    have h2 : ContinuousOn (fun x : ℝ => h8F a Φ N μ (j + k + n) (x : ℂ)) (Ioi bt) :=
      (h8F_continuousOn_strip (by linarith) hΦ hN1 μ (j + k + n)).comp
        Complex.continuous_ofReal.continuousOn (fun x _ => by simp)
    exact h1.mul h2
  have hpart_meas : ∀ M : ℕ, AEStronglyMeasurable
      (fun x : ℝ => ∑ n ∈ Finset.range M,
        multCoeff (a * cs Δ) (P (-Complex.I * (slitV bt x : ℂ))) n *
          h8F a Φ N μ (j + k + n) (x : ℂ)) (volume.restrict (Ioi bt)) := fun M =>
    Finset.aestronglyMeasurable_fun_sum _ fun n _ =>
      (hterm_cont n).aestronglyMeasurable measurableSet_Ioi
  refine aestronglyMeasurable_of_tendsto_ae atTop hpart_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
  set B : ℝ := 204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
    ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
  have hsum_m := (coef_summable_and_tsum_norm_multCoeff hs (a * cs Δ)
    (-Complex.I * (slitV bt x : ℂ))).1
  have hsum : Summable fun n : ℕ =>
      multCoeff (a * cs Δ) (P (-Complex.I * (slitV bt x : ℂ))) n *
        h8F a Φ N μ (j + k + n) (x : ℂ) := by
    refine Summable.of_norm ((hsum_m.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_h8F_le_muPlus ha hN hN1 hμ (j + k + n) (by simp) hΦ) (norm_nonneg _)
  exact hsum.hasSum.tendsto_sum_nat

/-- **`eq:K15` (`spinnotes:K2`(1), unnormalised witness form for `P_{K, 0}`, sharper `a²` rate):**
uses the radius-2 tail and reuses `SpinZK1Slit.summable_and_tsum_slit_envelope_le` + `spinZ_eqF29`
+ Tonelli (unconditional; no `K1PosHyp`). -/
theorem coef_eqK15_witness (hs : CoefSym K P gt W)
    (hcs : ∀ Δ : ℝ, 0 ≤ Δ → 0 ≤ cs Δ) (hcs1 : ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 1 → cs Δ ≤ 1)
    (hWs : ∃ C : ℝ, 0 < C ∧ ∀ v ∈ Ico (0 : ℝ) 1, W (-Complex.I * (v : ℂ)) ≤ C * (1 + slitX 1 v))
    {bt_lo : ℝ} (hlo : 0 < bt_lo) :
    ∃ C : ℝ, 0 < C ∧ ∀ {bt a : ℝ}, bt_lo ≤ bt → 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) ≤ 1 →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∀ {S : ℝ → ℝ}, Measurable S →
      (∀ x : ℝ, bt < x → ∀ n : ℕ,
        ‖multCoeff (a * cs ((j : ℝ) / (2 * a))) (P (-Complex.I * (slitV bt x : ℂ))) n‖ ≤
          Real.exp (a * (S x + slitFx ((j : ℝ) / (2 * a)) x ((k : ℝ) / a + (n : ℝ) / a)))) →
      let Δ : ℝ := (j : ℝ) / (2 * a)
      let f : ℝ → ℝ := fun x =>
        ‖coefSlitSlice P cs bt a Φ N μ j k x‖ *
          (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) * Real.exp (-a * S x)
      IntegrableOn f (Ioi bt) ∧
      ∫ x in Ioi bt, f x ≤
        C * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C_2, hC2_pos, hrad2⟩ := coefSlit_radius_two_bound hs hWs hlo
  obtain ⟨C_sum, hCsum_pos, hCsum⟩ :=
    summable_and_tsum_slit_envelope_le (M₁ := 4 * C_2) (M₂ := 6144) (by positivity) (by positivity)
  obtain ⟨C_F29, hCF29_pos, hF29⟩ := spinZ_eqF29
  refine ⟨C_F29 * C_sum, by positivity,
    fun {bt a} hbt ha {N μ j k} hN hN1 hμ hNμ hΔ {Φ} hΦ {S} hS_meas hwit => ?_⟩
  intro Δ f
  have hbt_pos : 0 < bt := lt_of_lt_of_le hlo hbt
  have ha_pos : 0 < a := by linarith
  have hΔ0 : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hσ0 : 0 ≤ cs Δ := hcs _ hΔ0
  have hσ1 : cs Δ ≤ 1 := hcs1 _ hΔ0 hΔ
  have hM_nn : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := integral_nonneg fun _ => abs_nonneg _
  let B_env : ℕ → ℝ := fun n =>
    if n = 0 then 1
    else min 1 ((4 * C_2 * a / (n : ℝ)) ^ 2) + min 1 (6144 / (n : ℝ) ^ 4)
  have hB_nn : ∀ n : ℕ, 0 ≤ B_env n := fun n => by
    by_cases hn : n = 0
    · simp [B_env, hn]
    · simp only [B_env, hn, ↓reduceIte]
      exact add_nonneg (le_min zero_le_one (sq_nonneg _)) (le_min zero_le_one (by positivity))
  obtain ⟨hB_sum, hB_tsum⟩ := hCsum (show 1 ≤ a by linarith)
  let fF29 : ℕ → ℝ → ℝ := fun n x =>
    ‖h8F a Φ N μ (j + (k + n)) (x : ℂ)‖ * slitW0 x *
      Real.exp (4 * π * a * (Real.sqrt (x ^ 2 + Δ + ((k + n : ℕ) : ℝ) / (2 * a)) + x))
  have hfF29_nn : ∀ n x, 0 ≤ fF29 n x := fun n x =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (slitW0_nonneg x)) (Real.exp_pos _).le
  have hfF29_meas : ∀ n : ℕ, Measurable (fun x => ENNReal.ofReal (B_env n * fF29 n x)) := by
    intro n
    have hcont_h8 : Continuous (fun x : ℝ => ‖h8F a Φ N μ (j + (k + n)) (x : ℂ)‖) := by
      have heq : (fun x : ℝ => ‖h8F a Φ N μ (j + (k + n)) (x : ℂ)‖) =
          fun x => |h8Shift a Φ N μ (j + (k + n)) x| := by
        ext x; rw [h8F_eq_shift_real ha_pos hΦ N μ (j + (k + n)) x, Complex.norm_real, Real.norm_eq_abs]
      rw [heq]; exact (continuous_h8Shift hΦ N μ (j + (k + n))).abs
    have hcont_w : Continuous slitW0 := by
      unfold slitW0
      exact (continuous_const.min (continuous_pow 2)).div (continuous_const.add continuous_abs)
        fun x => by positivity
    have hcont_e : Continuous (fun x : ℝ =>
        Real.exp (4 * π * a * (Real.sqrt (x ^ 2 + Δ + ((k + n : ℕ) : ℝ) / (2 * a)) + x))) := by
      fun_prop
    exact ENNReal.continuous_ofReal.comp (continuous_const.mul ((hcont_h8.mul hcont_w).mul hcont_e)) |>.measurable
  have hpt : ∀ x ∈ Ioi bt, ENNReal.ofReal (f x) ≤ ∑' n : ℕ, ENNReal.ofReal (B_env n * fF29 n x) := by
    intro x hx
    have hx_gt : bt < x := hx
    have hx_pos : 0 < x := hbt_pos.trans hx_gt
    set v : ℝ := slitV bt x with hv_def
    have hv : v ∈ Ioo (0 : ℝ) 1 := slitV_mem_Ioo hbt_pos hx_gt
    have hxv : slitX (aOfBt bt) v = x := slitX_slitV hbt_pos hx_gt
    have hP_bd : ∀ q : ℂ, ‖q‖ = 2 → ‖P (-Complex.I * (v : ℂ)) q‖ ≤ C_2 * (1 + x) := by
      intro q hq; rw [← hxv]; exact hrad2 hbt v hv q hq
    have hgn : ∀ n : ℕ,
        (1 + x)⁻¹ ^ 8 * ‖multCoeff (a * cs Δ) (P (-Complex.I * (v : ℂ))) n‖ *
            Real.exp (-a * slitFx Δ x ((k : ℝ) / a + (n : ℝ) / a) - a * S x) ≤ B_env n := fun n =>
      coefSlit_gn_envelope_bound hs hC2_pos ha_pos hσ0 hσ1 hx_pos.le hP_bd (hwit x hx_gt) n
    set B_h8 : ℝ := 204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
      ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
    have hsum_m := (coef_summable_and_tsum_norm_multCoeff hs (a * cs Δ) (-Complex.I * (v : ℂ))).1
    have hsum_term : Summable fun n : ℕ =>
        ‖multCoeff (a * cs Δ) (P (-Complex.I * (v : ℂ))) n *
          h8F a Φ N μ (j + k + n) (x : ℂ)‖ :=
      (hsum_m.mul_right B_h8).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (norm_h8F_le_muPlus ha hN hN1 hμ (j + k + n) (by simp) hΦ) (norm_nonneg _)
    set W_x : ℝ := (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) * Real.exp (-a * S x)
    have hWx_nn : 0 ≤ W_x := by have := slitW0_nonneg x; positivity
    have hnorm_slice : ‖coefSlitSlice P cs bt a Φ N μ j k x‖ ≤
        ∑' n : ℕ, ‖multCoeff (a * cs Δ) (P (-Complex.I * (v : ℂ))) n *
          h8F a Φ N μ (j + k + n) (x : ℂ)‖ :=
      norm_tsum_le_tsum_norm hsum_term
    have hf_le_tsum : f x ≤ ∑' n : ℕ,
        ‖multCoeff (a * cs Δ) (P (-Complex.I * (v : ℂ))) n *
          h8F a Φ N μ (j + k + n) (x : ℂ)‖ * W_x := by
      calc f x = ‖coefSlitSlice P cs bt a Φ N μ j k x‖ * W_x := by dsimp [f, W_x]; ring
        _ ≤ (∑' n, ‖multCoeff (a * cs Δ) (P (-Complex.I * (v : ℂ))) n *
              h8F a Φ N μ (j + k + n) (x : ℂ)‖) * W_x :=
            mul_le_mul_of_nonneg_right hnorm_slice hWx_nn
        _ = ∑' n, ‖multCoeff (a * cs Δ) (P (-Complex.I * (v : ℂ))) n *
              h8F a Φ N μ (j + k + n) (x : ℂ)‖ * W_x := tsum_mul_right.symm
    have hterm_le : ∀ n : ℕ,
        ‖multCoeff (a * cs Δ) (P (-Complex.I * (v : ℂ))) n *
          h8F a Φ N μ (j + k + n) (x : ℂ)‖ * W_x ≤ B_env n * fF29 n x := by
      intro n
      have harg_eq : x ^ 2 + Δ + ((k + n : ℕ) : ℝ) / (2 * a) =
          x ^ 2 + Δ + ((k : ℝ) / a + (n : ℝ) / a) / 2 := by
        push_cast; field_simp [ha_pos.ne']
      have hexp_eq : Real.exp (12 * a * spinL Δ x) * Real.exp (-a * S x) =
          Real.exp (-a * slitFx Δ x ((k : ℝ) / a + (n : ℝ) / a) - a * S x) *
            Real.exp (4 * π * a * (Real.sqrt (x ^ 2 + Δ + ((k + n : ℕ) : ℝ) / (2 * a)) + x)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1
        unfold spinL slitFx; rw [abs_of_pos hx_pos, harg_eq]; ring
      have hrew : ‖multCoeff (a * cs Δ) (P (-Complex.I * (v : ℂ))) n *
            h8F a Φ N μ (j + k + n) (x : ℂ)‖ * W_x =
          ((1 + x)⁻¹ ^ 8 * ‖multCoeff (a * cs Δ) (P (-Complex.I * (v : ℂ))) n‖ *
            Real.exp (-a * slitFx Δ x ((k : ℝ) / a + (n : ℝ) / a) - a * S x)) * fF29 n x := by
        dsimp only [W_x, fF29]
        rw [norm_mul, show j + (k + n) = j + k + n by omega]
        have h1 : slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8 * Real.exp (-a * S x) =
            (1 + x)⁻¹ ^ 8 * slitW0 x * (Real.exp (12 * a * spinL Δ x) * Real.exp (-a * S x)) := by
          rw [inv_pow]; ring
        rw [h1, hexp_eq]; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (hgn n) (hfF29_nn n x)
    calc ENNReal.ofReal (f x)
        ≤ ENNReal.ofReal (∑' n, ‖multCoeff (a * cs Δ) (P (-Complex.I * (v : ℂ))) n *
            h8F a Φ N μ (j + k + n) (x : ℂ)‖ * W_x) := ENNReal.ofReal_le_ofReal hf_le_tsum
      _ = ∑' n, ENNReal.ofReal (‖multCoeff (a * cs Δ) (P (-Complex.I * (v : ℂ))) n *
            h8F a Φ N μ (j + k + n) (x : ℂ)‖ * W_x) :=
          ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) hWx_nn)
            (hsum_term.mul_right W_x)
      _ ≤ ∑' n, ENNReal.ofReal (B_env n * fF29 n x) :=
          tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (hterm_le n)
  -- Tonelli + `spinZ_eqF29`
  have hlint_le : ∫⁻ x in Ioi bt, ENNReal.ofReal (f x) ≤
      ENNReal.ofReal (C_F29 * C_sum * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 *
        ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
    have hstep1 : ∫⁻ x in Ioi bt, ENNReal.ofReal (f x) ≤
        ∫⁻ x in Ioi bt, ∑' n : ℕ, ENNReal.ofReal (B_env n * fF29 n x) :=
      setLIntegral_mono' measurableSet_Ioi hpt
    rw [lintegral_tsum (fun n => (hfF29_meas n).aemeasurable)] at hstep1
    have hterm_int : ∀ n : ℕ,
        ∫⁻ x in Ioi bt, ENNReal.ofReal (B_env n * fF29 n x) ≤
          ENNReal.ofReal ((C_F29 * a * (1 + Real.sqrt ((k : ℝ) / a)) *
            ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
            ((1 + Real.sqrt ((n : ℝ) / a)) * B_env n)) := by
      intro n
      obtain ⟨hInt_n, hBnd_n⟩ := hF29 ha hNμ hΔ hbt_pos.le (ℓ := k + n) hΦ
      have hInt_Bn : IntegrableOn (fun x => B_env n * fF29 n x) (Ioi bt) :=
        hInt_n.const_mul (B_env n)
      rw [← ofReal_integral_eq_lintegral_ofReal hInt_Bn
        (Eventually.of_forall fun x => mul_nonneg (hB_nn n) (hfF29_nn n x))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_const_mul]
      have hsqrt_split : 1 + Real.sqrt (((k + n : ℕ) : ℝ) / a) ≤
          (1 + Real.sqrt ((k : ℝ) / a)) * (1 + Real.sqrt ((n : ℝ) / a)) := by
        have hadd : ((k + n : ℕ) : ℝ) / a = (k : ℝ) / a + (n : ℝ) / a := by push_cast; ring
        rw [hadd]
        exact one_add_sqrt_add_le (by positivity) (by positivity)
      calc B_env n * ∫ x in Ioi bt, fF29 n x
          ≤ B_env n * (C_F29 * a * (1 + Real.sqrt (((k + n : ℕ) : ℝ) / a)) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) :=
            mul_le_mul_of_nonneg_left hBnd_n (hB_nn n)
        _ ≤ B_env n * (C_F29 * a * ((1 + Real.sqrt ((k : ℝ) / a)) * (1 + Real.sqrt ((n : ℝ) / a))) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
            have h1 : C_F29 * a * (1 + Real.sqrt (((k + n : ℕ) : ℝ) / a)) *
                  ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) ≤
                C_F29 * a * ((1 + Real.sqrt ((k : ℝ) / a)) * (1 + Real.sqrt ((n : ℝ) / a))) *
                  ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by gcongr
            exact mul_le_mul_of_nonneg_left h1 (hB_nn n)
        _ = (C_F29 * a * (1 + Real.sqrt ((k : ℝ) / a)) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
            ((1 + Real.sqrt ((n : ℝ) / a)) * B_env n) := by ring
    set P : ℝ := C_F29 * a * (1 + Real.sqrt ((k : ℝ) / a)) *
      ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
    have hP_nn : 0 ≤ P := by positivity
    calc ∫⁻ x in Ioi bt, ENNReal.ofReal (f x)
        ≤ ∑' n : ℕ, ∫⁻ x in Ioi bt, ENNReal.ofReal (B_env n * fF29 n x) := hstep1
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (P * ((1 + Real.sqrt ((n : ℝ) / a)) * B_env n)) :=
          tsum_le_tsum hterm_int
      _ = ENNReal.ofReal (∑' n : ℕ, P * ((1 + Real.sqrt ((n : ℝ) / a)) * B_env n)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hP_nn
            (mul_nonneg (by positivity) (hB_nn n))) (hB_sum.mul_left P)).symm
      _ ≤ ENNReal.ofReal (C_F29 * C_sum * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 *
            ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [tsum_mul_left]
          calc P * ∑' n : ℕ, (1 + Real.sqrt ((n : ℝ) / a)) * B_env n
              ≤ P * (C_sum * a) := mul_le_mul_of_nonneg_left hB_tsum hP_nn
            _ = C_F29 * C_sum * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 *
                  ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by dsimp [P]; ring
  have hf_nn : ∀ x ∈ Ioi bt, 0 ≤ f x := fun x hx => by
    have hx0 : 0 < x := hbt_pos.trans hx
    have hw := slitW0_nonneg x
    dsimp [f]; positivity
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi bt)) := by
    have h1 := (aestronglyMeasurable_coefSlitSlice (cs := cs) hs hbt_pos ha (j := j) (k := k) hN hN1 hμ hΦ).norm
    have h2 : ContinuousOn (fun x : ℝ => slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8)
        (Ioi bt) := by
      have hw : Continuous slitW0 := by
        unfold slitW0
        exact (continuous_const.min (continuous_pow 2)).div (continuous_const.add continuous_abs)
          fun x => by positivity
      have he : Continuous (fun x : ℝ => Real.exp (12 * a * spinL Δ x)) := by unfold spinL; fun_prop
      exact ((hw.mul he).continuousOn).div (by fun_prop)
        (fun x hx => by have : 0 < x := hbt_pos.trans hx; positivity)
    have h3 : Measurable (fun x : ℝ => Real.exp (-a * S x)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul hS_meas)
    exact (h1.mul (h2.aestronglyMeasurable measurableSet_Ioi)).mul h3.aestronglyMeasurable
  have hf_int : IntegrableOn f (Ioi bt) := by
    refine ⟨hf_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hf_nn x hx)]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hf_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hf_nn x hx)] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_le

/-- **`eq:K15` (`spinnotes:K2`(1), normalised witness form for `P_{K, 0}`):**
for any measurable scaling `H : ℝ → ℂ` and measurable real-valued `S : ℝ → ℝ` (reduces to
`coef_eqK15_witness` via `S_raw x = S x + (H x).re`, never claiming `mbar_0 = 1`). -/
theorem coef_eqK15_norm_witness (hs : CoefSym K P gt W)
    (hcs : ∀ Δ : ℝ, 0 ≤ Δ → 0 ≤ cs Δ) (hcs1 : ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 1 → cs Δ ≤ 1)
    (hWs : ∃ C : ℝ, 0 < C ∧ ∀ v ∈ Ico (0 : ℝ) 1, W (-Complex.I * (v : ℂ)) ≤ C * (1 + slitX 1 v))
    {bt_lo : ℝ} (hlo : 0 < bt_lo) :
    ∃ C : ℝ, 0 < C ∧ ∀ {bt a : ℝ}, bt_lo ≤ bt → 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) ≤ 1 →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∀ {H : ℝ → ℂ} {S : ℝ → ℝ}, Measurable (fun x => (H x).re) → Measurable S →
      (∀ x : ℝ, bt < x → ∀ n : ℕ,
        ‖Complex.exp (-(a : ℂ) * H x) *
            multCoeff (a * cs ((j : ℝ) / (2 * a))) (P (-Complex.I * (slitV bt x : ℂ))) n‖ ≤
          Real.exp (a * (S x + slitFx ((j : ℝ) / (2 * a)) x ((k : ℝ) / a + (n : ℝ) / a)))) →
      let Δ : ℝ := (j : ℝ) / (2 * a)
      let f : ℝ → ℝ := fun x =>
        ‖Complex.exp (-(a : ℂ) * H x) * coefSlitSlice P cs bt a Φ N μ j k x‖ *
          (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) * Real.exp (-a * S x)
      IntegrableOn f (Ioi bt) ∧
      ∫ x in Ioi bt, f x ≤
        C * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C, hC_pos, hK15⟩ := coef_eqK15_witness hs hcs hcs1 hWs hlo
  refine ⟨C, hC_pos, fun {bt a} hbt ha {N μ j k} hN hN1 hμ hNμ hΔ {Φ} hΦ {H S} hH_meas hS_meas hwit => ?_⟩
  intro Δ f
  let S_raw : ℝ → ℝ := fun x => S x + (H x).re
  have hSraw_meas : Measurable S_raw := hS_meas.add hH_meas
  have hwit_raw : ∀ x : ℝ, bt < x → ∀ n : ℕ,
      ‖multCoeff (a * cs Δ) (P (-Complex.I * (slitV bt x : ℂ))) n‖ ≤
        Real.exp (a * (S_raw x + slitFx Δ x ((k : ℝ) / a + (n : ℝ) / a))) := by
    intro x hx n
    have h1 := hwit x hx n
    rw [norm_mul, Complex.norm_exp, show (-(a : ℂ) * H x).re = -a * (H x).re by
      rw [← Complex.ofReal_neg, Complex.re_ofReal_mul]] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (a * (H x).re)).le
    have hlhs : Real.exp (a * (H x).re) *
        (Real.exp (-a * (H x).re) *
          ‖multCoeff (a * cs Δ) (P (-Complex.I * (slitV bt x : ℂ))) n‖) =
        ‖multCoeff (a * cs Δ) (P (-Complex.I * (slitV bt x : ℂ))) n‖ := by
      rw [← mul_assoc, ← Real.exp_add, show a * (H x).re + -a * (H x).re = 0 by ring,
        Real.exp_zero, one_mul]
    have hrhs : Real.exp (a * (H x).re) *
        Real.exp (a * (S x + slitFx Δ x ((k : ℝ) / a + (n : ℝ) / a))) =
        Real.exp (a * (S_raw x + slitFx Δ x ((k : ℝ) / a + (n : ℝ) / a))) := by
      rw [← Real.exp_add]; congr 1; dsimp [S_raw]; ring
    rwa [hlhs, hrhs] at h2
  have hres := hK15 hbt ha hN hN1 hμ hNμ hΔ hΦ hSraw_meas hwit_raw
  have hf_eq : f = fun x =>
      ‖coefSlitSlice P cs bt a Φ N μ j k x‖ *
        (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) * Real.exp (-a * S_raw x) := by
    ext x; dsimp only [f, S_raw]
    rw [norm_mul, Complex.norm_exp, show (-(a : ℂ) * H x).re = -a * (H x).re by
      rw [← Complex.ofReal_neg, Complex.re_ofReal_mul]]
    have hexp : Real.exp (-a * (H x).re) * Real.exp (-a * S x) =
        Real.exp (-a * (S x + (H x).re)) := by rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-a * (H x).re) * ‖coefSlitSlice P cs bt a Φ N μ j k x‖ *
          (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) * Real.exp (-a * S x)
        = ‖coefSlitSlice P cs bt a Φ N μ j k x‖ *
          (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) *
          (Real.exp (-a * (H x).re) * Real.exp (-a * S x)) := by ring
      _ = _ := by rw [hexp]
  rwa [hf_eq]


lemma measurable_coefH_slit_re (Hh : ℂ → ℂ)
    (hHc : ContinuousOn Hh ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}))
    {bt : ℝ} (hbt : 0 < bt) (Δ : ℝ) :
    Measurable (fun x : ℝ => if bt < x then ((Δ : ℂ) * Hh (-Complex.I * (slitV bt x : ℂ))).re else 0) := by
  have hcont : ContinuousOn (fun x : ℝ => ((Δ : ℂ) * Hh (-Complex.I * (slitV bt x : ℂ))).re)
      (Ioi bt) := by
    have hmaps : MapsTo (fun x : ℝ => -Complex.I * ((slitV bt x : ℝ) : ℂ)) (Ioi bt)
        ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}) := by
      intro x hx
      have hv := slitV_mem_Ioo hbt hx
      refine ⟨by simp, ?_⟩
      rintro (h | h) <;> (have := congrArg Complex.im h; simp at this; linarith [hv.1, hv.2])
    have hc := hHc.comp
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (slitV_continuousOn bt)))
      hmaps
    exact Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hc)
  refine measurable_of_isOpen fun U hU => ?_
  by_cases h0 : (0 : ℝ) ∈ U
  · have hpre : (fun x : ℝ => if bt < x then ((Δ : ℂ) * Hh (-Complex.I * (slitV bt x : ℂ))).re else 0) ⁻¹' U =
        ((Ioi bt) ∩ (fun x : ℝ => ((Δ : ℂ) * Hh (-Complex.I * (slitV bt x : ℂ))).re) ⁻¹' U) ∪
          (Ioi bt)ᶜ := by
      ext x; by_cases hx : bt < x <;> simp [hx, h0, Set.mem_Ioi]
      exact not_lt.mp hx
    rw [hpre]
    exact (hcont.isOpen_inter_preimage isOpen_Ioi hU).measurableSet.union measurableSet_Ioi.compl
  · have hpre : (fun x : ℝ => if bt < x then ((Δ : ℂ) * Hh (-Complex.I * (slitV bt x : ℂ))).re else 0) ⁻¹' U =
        (Ioi bt) ∩ (fun x : ℝ => ((Δ : ℂ) * Hh (-Complex.I * (slitV bt x : ℂ))).re) ⁻¹' U := by
      ext x; by_cases hx : bt < x <;> simp [hx, h0, Set.mem_Ioi]
    rw [hpre]
    exact (hcont.isOpen_inter_preimage isOpen_Ioi hU).measurableSet

/-- **`eq:K15` (`spinnotes:K2`(1), directly from `SpinZEnclosures.IsSlitMajCauchy F κ Δ Sm`)** for a
slit family `F` with `F.slitP v = c(Δ) P(-i v)` and `F.slitH v = c(Δ) h(-i v)` (`c = cs`):
because `P` is an entire polynomial in `q`, `IsSlitMajCauchy` (only `ρ > 0`) suffices with no
pole-disc side condition, yielding the sharp `a²` rate directly. -/
theorem coef_eqK15_of_cauchy (hs : CoefSym K P gt W)
    (hcs : ∀ Δ : ℝ, 0 ≤ Δ → 0 ≤ cs Δ) (hcs1 : ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 1 → cs Δ ≤ 1)
    (hWs : ∃ C : ℝ, 0 < C ∧ ∀ v ∈ Ico (0 : ℝ) 1, W (-Complex.I * (v : ℂ)) ≤ C * (1 + slitX 1 v))
    (Hh : ℂ → ℂ)
    (hHc : ContinuousOn Hh ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}))
    {bt_lo : ℝ} (hlo : 0 < bt_lo) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ a : ℝ}, 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) ≤ 1 →
      bt_lo ≤ btOf κ ((j : ℝ) / (2 * a)) →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∀ {Sm : ℝ → ℝ}, Measurable Sm → ∀ {F : Fam},
      (∀ v ∈ Ioo (0 : ℝ) 1, ∀ q : ℂ,
        F.slitP v q = ((cs ((j : ℝ) / (2 * a)) : ℝ) : ℂ) * P (-Complex.I * (v : ℂ)) q) →
      (∀ v ∈ Ioo (0 : ℝ) 1,
        F.slitH v = ((cs ((j : ℝ) / (2 * a)) : ℝ) : ℂ) * Hh (-Complex.I * (v : ℂ))) →
      IsSlitMajCauchy F κ ((j : ℝ) / (2 * a)) Sm →
      let Δ : ℝ := (j : ℝ) / (2 * a)
      let bt : ℝ := btOf κ Δ
      let f : ℝ → ℝ := fun x =>
        ‖Complex.exp (-(a : ℂ) * (((cs Δ : ℝ) : ℂ) * Hh (-Complex.I * (slitV bt x : ℂ)))) *
            coefSlitSlice P cs bt a Φ N μ j k x‖ *
          (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) *
          Real.exp (-a * Sm (slitV bt x))
      IntegrableOn f (Ioi bt) ∧
      ∫ x in Ioi bt, f x ≤
        C * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C, hC_pos, hK15⟩ := coef_eqK15_norm_witness hs hcs hcs1 hWs hlo
  refine ⟨C, hC_pos, fun {κ a} ha {N μ j k} hN hN1 hμ hNμ hΔ hbt {Φ} hΦ {Sm} hSm_meas {F} hFP hFH hcauchy => ?_⟩
  intro Δ bt f
  have hbt_pos : 0 < bt := lt_of_lt_of_le hlo hbt
  have ha_pos : 0 < a := by linarith
  have hA_eq : aOfBt bt = AOf κ Δ := rfl
  let H : ℝ → ℂ := fun x =>
    if bt < x then ((cs Δ : ℝ) : ℂ) * Hh (-Complex.I * (slitV bt x : ℂ)) else 0
  have hH_meas : Measurable (fun x => (H x).re) := by
    have heq : (fun x => (H x).re) =
        fun x => if bt < x then (((cs Δ : ℝ) : ℂ) * Hh (-Complex.I * (slitV bt x : ℂ))).re else 0 := by
      ext x; dsimp only [H]; split_ifs <;> simp
    rw [heq]; exact measurable_coefH_slit_re Hh hHc hbt_pos (cs Δ)
  have hSv_meas : Measurable (fun x => Sm (slitV bt x)) :=
    hSm_meas.comp ((Real.continuous_sqrt.comp (by fun_prop)).div (by fun_prop)
      (fun x => (Real.cosh_pos _).ne')).measurable
  have hcoef : ∀ x : ℝ, bt < x → ∀ n : ℕ,
      ‖Complex.exp (-(a : ℂ) * H x) *
          multCoeff (a * cs Δ) (P (-Complex.I * (slitV bt x : ℂ))) n‖ ≤
        Real.exp (a * (Sm (slitV bt x) + slitFx Δ x ((k : ℝ) / a + (n : ℝ) / a))) := by
    intro x hx n
    simp only [H, hx, ↓reduceIte]
    set v : ℝ := slitV bt x
    have hv : v ∈ Ioo (0 : ℝ) 1 := slitV_mem_Ioo hbt_pos hx
    have hxv : slitX (AOf κ Δ) v = x := by rw [← hA_eq]; exact slitX_slitV hbt_pos hx
    obtain ⟨ρ, hρ_pos, hρ_bd⟩ := (hcauchy v hv).2 ((n : ℝ) / a) (by positivity)
    set M : ℝ := Sm v + slitFx Δ x ((k : ℝ) / a + (n : ℝ) / a) +
      ((n : ℝ) / a) * Real.log ρ + (((cs Δ : ℝ) : ℂ) * Hh (-Complex.I * (v : ℂ))).re
    have hM : ∀ q : ℂ, ‖q‖ = ρ →
        (((cs Δ : ℝ) : ℂ) * P (-Complex.I * (v : ℂ)) q).re ≤ M := by
      intro q hq
      have hq_polar : q = (ρ : ℂ) * Complex.exp ((q.arg : ℂ) * Complex.I) := by
        rw [← hq, Complex.norm_mul_exp_arg_mul_I]
      have h1 := hρ_bd q.arg
      rw [hFP v hv, hFH v hv] at h1
      rw [hxv, ← hq_polar] at h1
      have hfx_mono : slitFx Δ x ((n : ℝ) / a) ≤ slitFx Δ x ((k : ℝ) / a + (n : ℝ) / a) :=
        slitFx_mono (by linarith [show (0 : ℝ) ≤ (k : ℝ) / a by positivity])
      unfold slitFx at hfx_mono
      dsimp only [M, slitFx, Δ] at h1 hfx_mono ⊢
      linarith
    have hC := multCoeff_cauchy (a := a) ha_pos.le
      (P := fun q => ((cs Δ : ℝ) : ℂ) * P (-Complex.I * (v : ℂ)) q)
      ((differentiable_const _).mul (hs.differentiable _)) hρ_pos hM n
    rw [multCoeff_const_mul a (cs Δ)] at hC
    rw [norm_mul, Complex.norm_exp, show (-(a : ℂ) * (((cs Δ : ℝ) : ℂ) * Hh (-Complex.I * (v : ℂ)))).re =
      -a * (((cs Δ : ℝ) : ℂ) * Hh (-Complex.I * (v : ℂ))).re by
      rw [← Complex.ofReal_neg, Complex.re_ofReal_mul]]
    calc Real.exp (-a * (((cs Δ : ℝ) : ℂ) * Hh (-Complex.I * (v : ℂ))).re) *
            ‖multCoeff (a * cs Δ) (P (-Complex.I * (v : ℂ))) n‖
        ≤ Real.exp (-a * (((cs Δ : ℝ) : ℂ) * Hh (-Complex.I * (v : ℂ))).re) *
            (ρ⁻¹ ^ n * Real.exp (a * M)) :=
          mul_le_mul_of_nonneg_left hC (Real.exp_pos _).le
      _ = Real.exp (a * (Sm v + slitFx Δ x ((k : ℝ) / a + (n : ℝ) / a))) := by
          have hρ_pow : ρ⁻¹ ^ n = Real.exp (-(n : ℝ) * Real.log ρ) := by
            conv_lhs => rw [← Real.exp_log hρ_pos]
            rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
          rw [hρ_pow, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 1; dsimp only [M]; field_simp [ha_pos.ne']; ring
  have hres := hK15 hbt ha hN hN1 hμ hNμ hΔ hΦ hH_meas hSv_meas hcoef
  have heq_Ioi : EqOn (fun x =>
      ‖Complex.exp (-(a : ℂ) * H x) * coefSlitSlice P cs bt a Φ N μ j k x‖ *
        (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) *
        Real.exp (-a * Sm (slitV bt x))) f (Ioi bt) := fun x hx => by
    have hx' : bt < x := hx
    simp only [H, f, hx', ↓reduceIte]
  refine ⟨hres.1.congr_fun heq_Ioi measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq_Ioi]
  exact hres.2

/-! ### Section 4: the inversion cost at `|q| = 3/2` -/

/-- **Inversion cost** (`spinnotes:K2`(2), `spinnotes:L3a` "inverse coefficients after reinstating the
harmonic factor"): if the Wiener norm is `W ζ ≤ C ‖ζ‖²`, then the inverse multiplier
`exp(-a c P(q; ζ))` has Taylor coefficients bounded at radius `3/2` by
`‖multCoeff (-(a c)) (P ζ) n‖ ≤ (2/3)^n exp(a c ((3/2)^K C) ‖ζ‖²)`. -/
theorem coef_inversion_cost (hs : CoefSym K P gt W) {ζ : ℂ} {C : ℝ}
    (hW : W ζ ≤ C * ‖ζ‖ ^ 2) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (n : ℕ) :
    ‖multCoeff (-(a * c)) (P ζ) n‖ ≤
      (2 / 3 : ℝ) ^ n * Real.exp (a * c * ((3 / 2 : ℝ) ^ K * C) * ‖ζ‖ ^ 2) := by
  rw [hs.eq ζ]
  have hC_inv := multCoeffInv_cauchy_poly (a := a * c) (mul_nonneg ha hc) K
    (fun r => gt r ζ) (ρ := 3 / 2) (by norm_num) n
  have hinv32 : ((3 / 2 : ℝ)⁻¹) = 2 / 3 := by norm_num
  rw [hinv32] at hC_inv
  refine hC_inv.trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hsum_le : ∑ r ∈ Finset.Icc 1 K, ‖gt r ζ‖ * (3 / 2 : ℝ) ^ r ≤
      (3 / 2 : ℝ) ^ K * C * ‖ζ‖ ^ 2 := by
    calc ∑ r ∈ Finset.Icc 1 K, ‖gt r ζ‖ * (3 / 2 : ℝ) ^ r
        ≤ ∑ r ∈ Finset.Icc 1 K, ‖gt r ζ‖ * (3 / 2 : ℝ) ^ K := by
          refine Finset.sum_le_sum fun r hr =>
            mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by norm_num) (Finset.mem_Icc.mp hr).2) (norm_nonneg _)
      _ = (3 / 2 : ℝ) ^ K * W ζ := by rw [← Finset.sum_mul, mul_comm, hs.W_def]
      _ ≤ (3 / 2 : ℝ) ^ K * (C * ‖ζ‖ ^ 2) := mul_le_mul_of_nonneg_left hW (by positivity)
      _ = (3 / 2 : ℝ) ^ K * C * ‖ζ‖ ^ 2 := by ring
  calc a * c * ∑ r ∈ Finset.Icc 1 K, ‖gt r ζ‖ * (3 / 2 : ℝ) ^ r
      ≤ a * c * ((3 / 2 : ℝ) ^ K * C * ‖ζ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (mul_nonneg ha hc)
    _ = a * c * ((3 / 2 : ℝ) ^ K * C) * ‖ζ‖ ^ 2 := by ring

/-! ### Axiom guards -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.norm_coefSlice_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.norm_coefSlice_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.coefSlice_differentiableOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.coefSlice_differentiableOn

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.coefEdge_eqK14_majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.coefEdge_eqK14_majorant

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.coefSlice_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.coefSlice_inversion

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.coef_eqK15_of_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.coef_eqK15_of_cauchy

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.coef_inversion_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.coef_inversion_cost

end FormalResearch.ModularBootstrap.Spin.SpinZ
