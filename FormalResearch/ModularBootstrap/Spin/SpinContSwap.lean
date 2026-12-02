module

public import FormalResearch.ModularBootstrap.Spin.SpinContMain

/-!
# The swap-invariant integer spectrum (`int:cont-spin`, swap clause)

The TeX asserts that the lower bound also holds with left-right swap invariance. The construction
of `SpinContMeasure` with source `κ = 1/2` gives an integer-counting atomic measure `μ` with half the
crossing source. Its symmetrisation `μ + μ∘swap⁻¹` is swap invariant, integer counting, supported in
the Liouville cone and carries the full source, so the gap of the swap-invariant spectrum is the same
as in the unrestricted construction. No hypothesis beyond the master results and `int:cont-spin` Step 3.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Spin

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Integrality

lemma spinThermalX_swap_eq (βL βR : ℝ) (p : ℝ × ℝ) :
    spinThermalX βL βR p.2 p.1 = spinThermalX βR βL p.1 p.2 := by
  unfold spinThermalX
  ring_nf

lemma spinThermalXVac_swap_eq (a βL βR : ℝ) :
    spinThermalXVac a βR βL = spinThermalXVac a βL βR := by
  unfold spinThermalXVac spinVacuumV
  ring_nf

lemma liouvilleCone_swap_iff (τ : ℝ) (p : ℝ × ℝ) :
    p.swap ∈ liouvilleCone τ ↔ p ∈ liouvilleCone τ := by
  simp only [liouvilleCone, mem_setOf_eq, Prod.fst_swap, Prod.snd_swap]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h1, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h1, by linarith⟩

lemma isClosed_liouvilleCone (τ : ℝ) : IsClosed (liouvilleCone τ) := by
  have h : liouvilleCone τ = {p : ℝ × ℝ | 0 ≤ p.1} ∩
      ({p : ℝ × ℝ | 0 ≤ p.2} ∩ {p : ℝ × ℝ | τ ≤ p.1 + p.2}) := by
    ext p
    simp [liouvilleCone, and_assoc]
  rw [h]
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_const (continuous_fst.add continuous_snd)))

/-- The swap-invariant symmetrisation of an atomic integer spectrum of source one-half. -/
theorem spin_swap_symmetrize {a τ : ℝ} (μ : Measure (ℝ × ℝ))
    (hμint : IsIntegerCounting μ)
    (ι : ℕ → Type) [∀ j, Fintype (ι j)] (x : ∀ j, ι j → ℝ × ℝ) (d : ∀ j, ι j → ℕ)
    (hd : ∀ j i, 1 ≤ d j i) (hμ : μ = Measure.sum (fun j => atomMeasure (x j) (d j)))
    (hsupp : μ (liouvilleCone τ)ᶜ = 0)
    (hlap : ∀ {β : ℝ}, 0 < β →
      Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * β * (p.1 + p.2))) μ)
    (hXint : ∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
      Integrable (fun p : ℝ × ℝ => spinThermalX βL βR p.1 p.2) μ)
    (hcr : ∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
      ∫ p : ℝ × ℝ, spinThermalX βL βR p.1 p.2 ∂μ = -(1 / 2 : ℝ) * spinThermalXVac a βL βR) :
    ∃ ν : Measure (ℝ × ℝ), IsIntegerCounting ν ∧ IsSwapInvariantMeasure ν ∧
      ν (liouvilleCone τ)ᶜ = 0 ∧
      (∀ {β : ℝ}, 0 < β →
        Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * β * (p.1 + p.2))) ν) ∧
      (∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
        ∫ p : ℝ × ℝ, spinThermalX βL βR p.1 p.2 ∂ν = -spinThermalXVac a βL βR) := by
  classical
  have hfin : ∀ K : Set (ℝ × ℝ), IsCompact K → μ K < ∞ := by
    intro K hK
    obtain ⟨n, hn⟩ := hμint.exists_nat hK.isClosed.measurableSet
      (by rw [hK.isClosed.closure_eq]; exact hK)
    rw [hn]
    exact ENNReal.natCast_lt_top n
  have hmap : μ.map Prod.swap = Measure.sum (fun j => atomMeasure (Prod.swap ∘ x j) (d j)) := by
    rw [hμ, Measure.map_sum measurable_swap.aemeasurable]
    congr 1
    funext j
    exact atomMeasure_map measurable_swap (x j) (d j)
  have hsum : μ + μ.map Prod.swap = Measure.sum (fun j =>
      atomMeasure (Sum.elim (x j) (Prod.swap ∘ x j)) (Sum.elim (d j) (d j))) := by
    rw [hmap]
    refine Measure.ext fun A hA => ?_
    rw [Measure.add_apply, hμ, Measure.sum_apply _ hA, Measure.sum_apply _ hA,
      Measure.sum_apply _ hA, ← ENNReal.tsum_add]
    refine tsum_congr fun j => ?_
    rw [atomMeasure_sum_type, Measure.add_apply]
  have hIC : IsIntegerCounting (μ + μ.map Prod.swap) := by
    rw [hsum]
    refine isIntegerCounting_tsum_atoms _ _ (fun j i => ?_) (fun K hK => ?_)
    · rcases i with i | i <;> simp [hd j i]
    · rw [← hsum, Measure.add_apply, Measure.map_apply measurable_swap hK.isClosed.measurableSet]
      have hpre : Prod.swap ⁻¹' K = Prod.swap '' K := (congrFun image_swap_eq_preimage_swap K).symm
      rw [hpre]
      exact ENNReal.add_lt_top.2 ⟨hfin K hK, hfin _ (hK.image continuous_swap)⟩
  have hinv : (μ + μ.map Prod.swap).map Prod.swap = μ + μ.map Prod.swap := by
    rw [Measure.map_add _ _ measurable_swap, Measure.map_map measurable_swap measurable_swap,
      show (Prod.swap ∘ Prod.swap : ℝ × ℝ → ℝ × ℝ) = id from funext Prod.swap_swap,
      Measure.map_id, add_comm]
  have hsupp' : (μ + μ.map Prod.swap) (liouvilleCone τ)ᶜ = 0 := by
    have hpre : Prod.swap ⁻¹' (liouvilleCone τ)ᶜ = (liouvilleCone τ)ᶜ := by
      ext p
      simp only [mem_preimage, mem_compl_iff]
      rw [liouvilleCone_swap_iff]
    rw [Measure.add_apply, Measure.map_apply measurable_swap (isClosed_liouvilleCone τ).measurableSet.compl,
      hpre, hsupp, add_zero]
  refine ⟨μ + μ.map Prod.swap, hIC, hinv, hsupp', ?_, ?_⟩
  · intro β hβ
    have hc : Continuous (fun p : ℝ × ℝ => Real.exp (-2 * π * β * (p.1 + p.2))) := by
      fun_prop
    refine (hlap hβ).add_measure ?_
    rw [integrable_map_measure hc.aestronglyMeasurable measurable_swap.aemeasurable]
    refine (hlap hβ).congr (Filter.Eventually.of_forall fun p => ?_)
    show Real.exp (-2 * π * β * (p.1 + p.2)) = Real.exp (-2 * π * β * (p.2 + p.1))
    congr 1
    ring
  · intro βL βR hL hR
    have hcX : Continuous (fun p : ℝ × ℝ => spinThermalX βL βR p.1 p.2) := by
      unfold spinThermalX
      fun_prop
    have hXs : Integrable (fun p : ℝ × ℝ => spinThermalX βL βR p.1 p.2) (μ.map Prod.swap) := by
      rw [integrable_map_measure hcX.aestronglyMeasurable measurable_swap.aemeasurable]
      refine (hXint hR hL).congr (Filter.Eventually.of_forall fun p => ?_)
      exact (spinThermalX_swap_eq βL βR p).symm
    rw [integral_add_measure (hXint hL hR) hXs, integral_map measurable_swap.aemeasurable
      hcX.aestronglyMeasurable]
    have hsw : ∫ p : ℝ × ℝ, spinThermalX βL βR (Prod.swap p).1 (Prod.swap p).2 ∂μ =
        ∫ p : ℝ × ℝ, spinThermalX βR βL p.1 p.2 ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun p => spinThermalX_swap_eq βL βR p)
    rw [hsw, hcr hL hR, hcr hR hL, spinThermalXVac_swap_eq]
    ring

/-- **INT-7 (`int:cont-spin`), swap-invariant integer half.**  For all large `c` (with `n = c - 1`,
`a = n/12`) there is a gap `τ` with `n/Λ_V + A_opt n^{1/3} - C₄ log n ≤ a + τ` (the constants of
`int_cont_spin`), and a swap-invariant integer-counting crossing spectrum on the Liouville quadrant
with gap `τ`. Differences from the TeX: the gap is existential, and the swap spectrum is built from the
source-one-half construction (`κ = 1/2`) symmetrised by `spin_swap_symmetrize`; no equality of the
swap-invariant and unrestricted optima is asserted. -/
theorem int_cont_spin_swap :
    ∃ C₄ c₄ : ℝ, ∀ c : ℝ, c₄ ≤ c → ∃ τ : ℝ,
      (c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3) - C₄ * Real.log (c - 1) ≤
          (c - 1) / 12 + τ ∧
      ∃ meas : SpinCrossingMeasureOn ((c - 1) / 12) (spinConeSlice (spinConeB 0) τ),
        IsIntegerCounting meas.ν ∧ IsSwapInvariantMeasure meas.ν := by
  obtain ⟨Cm, Cp, c₁, hCm, hCp, hc₁, hS4⟩ := spinS4
  obtain ⟨a₄, ha₄, hasymp⟩ := spinCont_shell_asymp
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (spin_regime_eventually (Cm + 1) (by linarith))
  have hev : ∀ᶠ c : ℝ in atTop, ∃ τ : ℝ,
      (c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3) - (Cm + 2) * Real.log (c - 1) ≤
          (c - 1) / 12 + τ ∧
      ∃ meas : SpinCrossingMeasureOn ((c - 1) / 12) (spinConeSlice (spinConeB 0) τ),
        IsIntegerCounting meas.ν ∧ IsSwapInvariantMeasure meas.ν := by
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
    have hT_hi : T ≤ (c - 1) / 12 := hreg2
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
    obtain ⟨μ, hμint, hsupp0, hlap, hcr, hXint, ⟨ι', hι', xp, dp, hdp, hμeq⟩⟩ :=
      spin_int_measure (a := (c - 1) / 12) (κ := 1 / 2)
        (by linarith) ha hT_lo hT_hi (le_refl _) (by norm_num) hasymp ν₀ hres
    have hsupp : μ (liouvilleCone (T - 1 / 2))ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr (staircaseT_subset_liouvilleCone (by linarith)))
        hsupp0
    obtain ⟨ν, hIC, hsw, hsuppν, hlapν, hcrν⟩ := spin_swap_symmetrize (a := (c - 1) / 12)
      (τ := T - 1 / 2) μ hμint ι' xp dp hdp hμeq hsupp (fun hβ => hlap hβ)
      (fun hL hR => hXint hL hR) (fun hL hR => hcr hL hR)
    refine ⟨T - 1 / 2, ?_, ?_⟩
    · have hinv : 1 / lambdaV = xiBar + 1 / 12 := by
        rw [xiBar_eq_inv_lambdaV_sub]; ring
      have hlamb : (c - 1) / lambdaV = (c - 1) * (xiBar + 1 / 12) := by
        rw [div_eq_mul_one_div, hinv]
      rw [hlamb]
      rw [hT]
      nlinarith [hlogpos]
    · refine ⟨⟨ν, ?_, fun hβ => hlapν hβ, fun hL hR => hcrν hL hR⟩, hIC, hsw⟩
      rw [spinConeSlice_quadrant]
      exact hsuppν
  obtain ⟨c₄, hc₄⟩ := Filter.eventually_atTop.1 hev
  exact ⟨Cm + 2, c₄, fun c hc => hc₄ c hc⟩


/-! ### Axiom guards -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.spin_swap_symmetrize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spin_swap_symmetrize

/-- info: 'FormalResearch.ModularBootstrap.Spin.int_cont_spin_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.int_cont_spin_swap

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinThermalX_swap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spinThermalX_swap_eq

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinThermalXVac_swap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spinThermalXVac_swap_eq

/-- info: 'FormalResearch.ModularBootstrap.Spin.liouvilleCone_swap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.liouvilleCone_swap_iff

/-- info: 'FormalResearch.ModularBootstrap.Spin.isClosed_liouvilleCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.isClosed_liouvilleCone

end FormalResearch.ModularBootstrap.Spin
