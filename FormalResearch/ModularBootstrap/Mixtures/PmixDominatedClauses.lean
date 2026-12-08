module

public import FormalResearch.ModularBootstrap.Mixtures.PmixMain
public import FormalResearch.ModularBootstrap.Mixtures.MixtureDualityExact
public import FormalResearch.ModularBootstrap.Integrality.IntMainSrc
public import FormalResearch.ModularBootstrap.Mixtures.VacGeneralFR

/-!
# Clauses (a)–(b) and Common-Source HB Rigidity for Corollary PM-S (`pmix:dominated`)

Source: `CFT/modular_bootstrap/paper/positive_mixtures.tex`, Corollary PM-S (`pmix:dominated`,
lines 675–693).

Defines `src_hb_rigidity_of_B`, `PmixDominatedClauseA`, `PmixDominatedClauseB`, and their proofs
`pmix_dominated_clause_a` and `pmix_dominated_clause_b`, bundling every proved conjunct of the
underlying source-level theorems (including the exponential decay bound in `pmix_dominated_vac`,
all conjuncts of `pmix_weight_c`, `pmix_crossing_a`, `ds_LP_compact_src`, `theorem_primal_full_src`,
`int_obstr_a_src`, `int_obstr_a_primal_src`, and `int:main` with its integer-optimiser first-cluster
prefactor). Assembled with Clause (c) in `Mixtures/PmixDominatedComplete`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal Asymptotics

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ArgPrinciple
open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.ModularBootstrap.ConcreteBootstrap FormalResearch.ModularBootstrap.FixedWeightTip
open FormalResearch.ModularBootstrap.Blowup FormalResearch.ModularBootstrap.Bessel
open FormalResearch.ModularBootstrap.ComplexBessel
open FormalResearch.ModularBootstrap.Duality FormalResearch.ModularBootstrap.Integrality
open FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.Upper.Rigidity
open FormalResearch.ModularBootstrap.Upper.FiniteReal FormalResearch.ModularBootstrap.Rigidity
open FormalResearch.ModularBootstrap.FoldTip FormalResearch.ModularBootstrap.LP
open FiniteRealDesign

/-! ### Common-source HB vague-limit and occupancy under `τ_j ≥ B_{n_j} - o(n_j^{1/3})` -/

/-- **`pmix:dominated` (c) / `pmix:rigidity` (c) for `CommonSource`**: along any crossing sequence on
`hbSiteSet D (F.s (c j)) ∪ [τ_j, ∞)` with `τ_j ≥ B(c_j) - η_j`, `η_j = o(c_j^{1/3})`, the spectral
measures converge vaguely to `hbQuadMeasure D`, prescribed-site normalised weights tend to
`hbQuadWeight D z`, and every prescribed site carries strictly positive mass eventually. -/
theorem src_hb_rigidity_of_B (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D)
    {c τ η : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hη : Tendsto (fun j => η j / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {ν : ℕ → Measure ℝ}
    (hν : ∀ᶠ j in atTop, ∃ meas : SourceCrossingMeasure C.src (c j / 12),
      ν j = meas.ν ∧ meas.ν (hbSiteSet D (F.s (c j)) ∪ Ici (τ j))ᶜ = 0)
    (hτ_ge : ∀ᶠ j in atTop, F.B C (c j) - η j ≤ τ j) :
    IsVagueLimit atTop (fun j => spectralMeasureSrc C.src (c j) (ν j)) (hbQuadMeasure D) ∧
    (∀ z ∈ D.S, z ≠ D.tm →
      Tendsto (fun j => (spectralMeasureSrc C.src (c j) (ν j)
        {uAiry (c j) (F.s (c j) z)}).toReal) atTop (𝓝 (hbQuadWeight D z))) ∧
    (∀ z ∈ D.S, z ≠ D.tm → ∀ᶠ j in atTop, 0 < ν j {F.s (c j) z}) := by
  have hτ_lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, levelTime (-cStar * D.tm - ε) (c j) ≤ τ j := by
    intro ε hε
    filter_upwards [hc.eventually (src_hb_threshold C D F (half_pos hε)),
      hη.eventually (gt_mem_nhds (half_pos hε)), hτ_ge, hc.eventually_gt_atTop 0]
      with j hB hηj hτj hcj
    have hp : 0 < (c j) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hcj _
    have hη_le : η j ≤ (ε / 2) * (c j) ^ ((1 : ℝ) / 3) := ((div_lt_iff₀ hp).1 hηj).le
    have hB1 : levelTime (-cStar * D.tm - ε / 2) (c j) ≤ F.B C (c j) := hB.1
    unfold levelTime at hB1 ⊢
    nlinarith
  have hτ_pos : ∀ᶠ j in atTop, 0 < τ j := by
    filter_upwards [hτ_lower 1 one_pos,
      hc.eventually (eventually_le_levelTime (-cStar * D.tm - 1) 1)] with j hj1 hj2
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hν.and ((hc.eventually_gt_atTop 0).and
    ((hc.eventually_ge_atTop (12 * C.a₀)).and ((hc.eventually F.eventually_pos).and hτ_pos))))
  have hex : ∀ j, ∃ meas : SourceCrossingMeasure C.src (c (j + N) / 12),
      ν (j + N) = meas.ν ∧ meas.ν (hbSiteSet D (F.s (c (j + N))) ∪ Ici (τ (j + N)))ᶜ = 0 :=
    fun j => (hN (j + N) (by omega)).1
  choose meas hmeas hsupp using hex
  let S : SrcHBSequence C D :=
    { c := fun j => c (j + N)
      meas := meas
      s := fun j => F.s (c (j + N))
      τ := fun j => τ (j + N)
      tendsto_c := hc.comp (tendsto_add_atTop_nat N)
      c_pos := fun j => (hN (j + N) (by omega)).2.1
      shift_le := fun j => (hN (j + N) (by omega)).2.2.1
      s_pos := fun j => (hN (j + N) (by omega)).2.2.2.1
      τ_pos := fun j => (hN (j + N) (by omega)).2.2.2.2
      supp := hsupp
      s_asymp := fun z hz hzt ε hε =>
        (hc.comp (tendsto_add_atTop_nat N)).eventually (F.s_asymp z hz hzt ε hε)
      τ_lower := fun ε hε => (tendsto_add_atTop_nat N).eventually (hτ_lower ε hε) }
  refine ⟨fun g hg hcs => ?_, fun z hz hzt => ?_, fun z hz hzt => ?_⟩
  · have h1 := src_hb_vagueLimit C D S g hg hcs
    rw [← tendsto_add_atTop_iff_nat N]
    exact h1.congr fun j => by
      dsimp only
      change ∫ u, g u ∂spectralMeasureSrc C.src (c (j + N)) (meas j).ν = _
      rw [← hmeas j]
  · have h1 := src_hb_atom_tendsto C D S hz hzt
    rw [← tendsto_add_atTop_iff_nat N]
    exact h1.congr fun j => by
      change (spectralMeasureSrc C.src (c (j + N)) (meas j).ν
        {uAiry (c (j + N)) (F.s (c (j + N)) z)}).toReal = _
      rw [← hmeas j]
  · refine eventually_of_add_nat (P := fun j => 0 < ν j {F.s (c j) z}) N ?_
    filter_upwards [src_hb_occupancy C D S hz hzt] with j hj
    rwa [hmeas j]

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_hb_rigidity_of_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_hb_rigidity_of_B

/-! ### Clauses (a) and (b) of Corollary PM-S (`pmix:dominated`) -/

/-- **Corollary PM-S (`pmix:dominated`), Clause (a)** (`positive_mixtures.tex:682–685`):
test class identity `Ā_{w,λ} = Ā_w(Q ≡ 1)` for large `n`, uniform weight conditions `(W1)`–`(W4)`
(`pmix:weight`(c)), real and complex Cardy asymptotes (`pmix:weight`(b)), full crossing sum rule
and comb vacuum bound `≤ C_λ = ‖λ‖_TV` (`pmix:crossing`), and general-`(f, r)` two-sided
fixed-design transfer (`pmix:vac`, including the explicit exponential decay bound) with `n' = n`
and amplitude `A = src.ampl`. -/
structure PmixDominatedClauseA (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) : Prop where
  testClass_eq_trivial : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c → ∀ {g : ℝ → ℝ},
    TestClass src (c / 12) g ↔ Crossing.TestClass (trivialProductProblem src.w src.hw) (c / 12) g
  weight_conditions :
    let C0 := CommonSource.ofCriterion src hZ hA
    ∃ U : SourceUniformAxioms src,
      U.p_e = (C0.F.m : ℝ) ∧ U.p_0 = ((C0.F.m + src.w - 1 : ℕ) : ℝ) ∧ U.p_K = (C0.F.m : ℝ) ∧
        U.p_u = 0 ∧ U.Q_star = src.amplC
  cardy_asymp :
    (∀ {x₀ : ℝ}, 0 < x₀ → ∃ C c₁ : ℝ, 0 ≤ C ∧ ∀ {c x : ℝ}, c₁ ≤ c → x₀ ≤ x →
      |src.cardyV (c / 12) (c * x ^ 2 / 3) /
        ((2 * x) ^ (src.w - 1) * besselAs (c * (2 * Real.pi * x / 3))) - src.ampl x| ≤ C / c) ∧
    (∀ {m₀ M₀ : ℝ}, 0 < m₀ → 0 ≤ M₀ → ∃ C c₀ : ℝ, 0 ≤ C ∧ ∀ {c : ℝ}, c₀ ≤ c →
      ∀ {b : ℂ}, b ∈ Box m₀ M₀ →
        ‖src.cardyVC (c / 12) ((c : ℂ) * b ^ 2 / 3) /
          ((2 * b) ^ (src.w - 1) * asC ((c : ℂ) * tipL b)) - src.amplC b‖ ≤ C / c)
  crossing_and_comb :
    let C0 := CommonSource.ofCriterion src hZ hA
    (∀ {a : ℝ}, C0.a₀ ≤ a → ∀ (meas : SourceCrossingMeasure src a) {g : ℝ → ℝ},
      TestClass src a g →
      ((∃ T : ℝ, ∀ t : ℝ, T ≤ t → 0 ≤ g t) →
        Integrable g meas.ν ∧ src.gVac a g + ∫ t, g t ∂meas.ν ≤ 0) ∧
      (∀ {q C : ℝ}, (src.w + 1 : ℝ) / 2 < q → 0 ≤ C →
        (∀ t : ℝ, 0 ≤ t → |g t| ≤ C * (1 + t) ^ (-q) * Real.exp (-4 * π * Real.sqrt (a * t))) →
        Integrable g meas.ν ∧ src.gVac a g + ∫ t, g t ∂meas.ν = 0) ∧
      (∀ {τ : ℝ}, meas.ν (Iio τ) = 0 → (∀ t : ℝ, τ ≤ t → 0 ≤ g t) → 0 ≤ src.gVac a g →
        src.gVac a g = 0 ∧ ∀ᵐ t ∂meas.ν, g t = 0)) ∧
    (∀ {c : ℝ} {H0 : ℂ → ℂ},
      (∀ r ∈ Icc 0 src.S, ‖H0 (Upper.Membership.bAlpha c (c / 12 - r))‖ ≤ 2) →
      ‖(1 / 2 : ℂ) * FiveTerm.CtuWeightComplexMeasure.sIntC src.μp src.μn
        (fun r => H0 (Upper.Membership.bAlpha c (c / 12 - r)))‖ ≤ src.tv)
  vac_transfer : ∀ {f r n : ℕ} (hfr : r + 2 ≤ 2 * f) {𝒦 : Set (FiniteRealDesign f r n)},
    IsCompactFamily 𝒦 → (∀ d ∈ 𝒦, d.Adm) →
    (∃ C_t : ℝ, 0 < C_t ∧ ∀ᶠ c : ℝ in atTop, 0 < c ∧ ∀ d ∈ 𝒦,
      TestClass src (c / 12) (frBumpG src.triv d c) ∧
      (∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ t : ℝ, 0 ≤ t →
        |frBumpG src.triv d c t| ≤
          C0 * Real.exp (-4 * π * Real.sqrt (c / 12 * t) - π * Real.sqrt (3 * t / c))) ∧
      (∀ t : ℝ, tAiry c d.q + C_t * c ^ (5 / 6 - 2 * gammaFR f r / 3) ≤ t →
        0 < frBumpG src.triv d c t) ∧
      (∀ t : ℝ, tAiry c d.q + 1 ≤ t → 0 < frBumpG src.triv d c t) ∧
      Integrable (psiAirySrc src c (frBumpG src.triv d c))) ∧
    (∀ R : ℝ, 0 ≤ R → ∀ ε : ℝ, 0 < ε → ∀ᶠ c in atTop, ∀ d ∈ 𝒦, ∀ u ∈ Icc (-R) R,
      |(normFSrc src f r c)⁻¹ * psiAirySrc src c (frBumpG src.triv d c) u -
        normC f r * d.Wr u| ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ c in atTop, ∀ d ∈ 𝒦,
      |(normFSrc src f r c)⁻¹ * (∫ u, psiAirySrc src c (frBumpG src.triv d c) u) -
        normC f r * ∫ u, d.Wr u| ≤ ε) ∧
    (∀ δ : ℝ, 0 < δ → (∀ d ∈ 𝒦, ∫ u, d.Wr u ≤ -δ) → ∀ᶠ c in atTop, ∀ d ∈ 𝒦,
      π * normC f r * δ * normFSrc src f r c ≤ src.gVac (c / 12) (frBumpG src.triv d c))

/-- Proof of Clause (a) of Corollary PM-S (`pmix:dominated`). -/
theorem pmix_dominated_clause_a (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) : PmixDominatedClauseA src hZ hA := by
  let C0 := CommonSource.ofCriterion src hZ hA
  refine
    { testClass_eq_trivial := by
        obtain ⟨c₀, hc₀, hiff⟩ := C0.F.exists_testClass_iff
        exact ⟨max c₀ (12 * C0.a₀), lt_of_lt_of_le hc₀ (le_max_left _ _), fun {c} hc {g} =>
          (hiff ((le_max_left _ _).trans hc)
            (C0.at_ (by linarith [(le_max_right c₀ (12 * C0.a₀)).trans hc]))).2⟩
      weight_conditions := pmix_weight_c C0
      cardy_asymp :=
        ⟨fun {x₀} hx₀ => by
          obtain ⟨C, c₁, -, hC, h⟩ := src.real_asymp (le_refl src.S) hx₀
          exact ⟨C, c₁, hC, h⟩,
        fun {m₀ M₀} hm hM => by
          obtain ⟨C, c₀, hC, -, h⟩ := src.complex_asymp (le_refl src.S) hm hM
          exact ⟨C, c₀, hC, h⟩⟩
      crossing_and_comb :=
        ⟨fun {a} ha meas {g} hg => pmix_crossing_a (C0.at_ ha) meas hg,
        fun {c H0} hb => comb_term_le hb⟩
      vac_transfer := fun {f r n} hfr {𝒦} hK hAdm => pmix_dominated_vac src hZ hA hfr hK hAdm }

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_dominated_clause_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_dominated_clause_a

/-- **Corollary PM-S (`pmix:dominated`), Clause (b)** (`positive_mixtures.tex:686–688`):
two-sided `O(1)` law and weak-test lower bound (`pmix:o1`), `T_weak = T_V` for large `n`, strong
duality, full `ds:LP` and `ds:primal` (clauses (a)–(d) including `IsGreatest`, finite active set,
`TF ∉ F`, inactivity of `E`, and minimizing-sequence convergence) on compact `F ⊂ (0, ∞)`,
`int:obstr`(a), and sharp `int:main` integer gap and first-cluster prefactor. -/
structure PmixDominatedClauseB (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) : Prop where
  two_sided_o1 :
    let C0 := CommonSource.ofCriterion src hZ hA
    ∃ c₁ D_m D_p : ℝ, 0 ≤ D_m ∧ 0 ≤ D_p ∧ 12 * C0.a₀ ≤ c₁ ∧ ∀ {c : ℝ}, c₁ ≤ c →
      TStar c - D_m ≤ src.T_weak c ∧ src.T_weak c ≤ src.T_V c ∧ src.T_V c ≤ TStar c + D_p ∧
      (∀ {T : ℝ} {g : ℝ → ℝ}, src.IsWeaklyFeasible (c / 12) T g → TStar c - D_m ≤ T)
  weak_eq_strict : ∀ᶠ c : ℝ in atTop, src.T_weak c = src.T_V c
  duality_and_lp :
    let C0 := CommonSource.ofCriterion src hZ hA
    ∀ {c : ℝ}, 12 * C0.a₀ ≤ c →
      Nonempty (DualityBundleS C0 c) ∧
      ∀ {F : Set ℝ}, IsCompact F → F ⊆ Ioi 0 →
        let TF := constrainedThresholdS src c F
        (thrInfS src (c / 12) F = ENNReal.ofReal TF ∧
          Tendsto (fun N => thrNS src (c / 12) F N) atTop (𝓝 (ENNReal.ofReal TF)) ∧
          (⨅ P : ℕ, thrNS src (c / 12) F (2 * P + 1)) = ENNReal.ofReal TF ∧
          IsGreatest {τ : ℝ | 0 < τ ∧ ∃ meas : SourceCrossingMeasure src (c / 12),
            meas.ν (F ∪ Ici τ)ᶜ = 0} TF) ∧
        (0 < src.T_V c ∧ src.T_V c ≤ TF ∧ (constrainedGapsS src c F).Nonempty) ∧
        (∃ gs : ℝ → ℝ,
          (TestClass src (c / 12) gs ∧ src.cardyNorm (c / 12) gs = 1 ∧
            src.gVac (c / 12) gs = 0 ∧ (∀ t ∈ F ∪ Ici TF, 0 ≤ gs t) ∧
            (∃ t : ℝ, 0 ≤ t ∧ gs t ≠ 0) ∧
            AnalyticOnNhd ℝ gs (Ioi (-(c / 12))) ∧
            (∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite) ∧
            DifferentiableOn ℂ (hankelContinuationW src.w c gs) openStrip) ∧
          ((∀ meas : SourceCrossingMeasure src (c / 12),
              meas.ν (F ∪ Ici TF)ᶜ = 0 → ∀ᵐ t ∂meas.ν, t ∈ F ∪ Ici TF ∧ gs t = 0) ∧
            (activeSet F gs TF).Finite ∧
            constrainedThresholdS src c (activeSet F gs TF) = TF ∧
            ∀ meas : SourceCrossingMeasure src (c / 12),
              meas.ν (activeSet F gs TF ∪ Ici TF)ᶜ = 0 ↔ meas.ν (F ∪ Ici TF)ᶜ = 0) ∧
          (TF ∉ F ∧
            ∀ meas : SourceCrossingMeasure src (c / 12),
              meas.ν (F ∪ Ici TF)ᶜ = 0 →
                (∃ Z : Set ℝ, (∀ R : ℝ, (Z ∩ Icc 0 R).Finite) ∧ meas.ν Zᶜ = 0) ∧
                0 < meas.ν {TF}) ∧
          (∀ E : Set ℝ, IsCompact E → E ⊆ Ioi 0 → (∀ t ∈ E, 0 < gs t) →
            constrainedThresholdS src c (F ∪ E) = TF ∧
            ∀ meas : SourceCrossingMeasure src (c / 12),
              meas.ν ((F ∪ E) ∪ Ici TF)ᶜ = 0 → meas.ν E = 0)) ∧
        (∀ {τ : ℕ → ℝ} {g : ℕ → ℝ → ℝ},
          (∀ k, src.IsFeasibleOn (c / 12) (F ∪ Ici (τ k)) (g k)) →
          Tendsto τ atTop (𝓝 TF) →
          (∀ k, src.cardyNorm (c / 12) (g k) = 1) →
          ∃ (φ : ℕ → ℕ) (gs : ℝ → ℝ), StrictMono φ ∧
            TestClass src (c / 12) gs ∧ src.cardyNorm (c / 12) gs = 1 ∧
            src.gVac (c / 12) gs = 0 ∧ (∀ t ∈ F ∪ Ici TF, 0 ≤ gs t) ∧
            (∃ t : ℝ, 0 ≤ t ∧ gs t ≠ 0) ∧
            AnalyticOnNhd ℝ gs (Ioi (-(c / 12))) ∧
            (∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite) ∧
            DifferentiableOn ℂ (hankelContinuationW src.w c gs) openStrip ∧
            TendstoLocallyUniformlyOn (fun k => hankelContinuationW src.w c (g (φ k)))
              (hankelContinuationW src.w c gs) atTop openStrip ∧
            TendstoUniformlyOn (fun k => hankelContinuationW src.w c (g (φ k)))
              (hankelContinuationW src.w c gs) atTop {b : ℂ | |b.im| ≤ 1 / 2} ∧
            Tendsto (fun k => src.cardyNorm (c / 12) (fun t => g (φ k) t - gs t))
              atTop (𝓝 0))
  integer_obstr_and_main :
    let C0 := CommonSource.ofCriterion src hZ hA
    (∀ {c : ℝ}, 12 * C0.a₀ ≤ c → ∀ {F : Set ℝ}, IsCompact F → F ⊆ Ioi 0 →
      (constrainedIntGapsS src c F).Nonempty →
      (0 < constrainedIntThresholdS src c F ∧
        constrainedIntThresholdS src c F ≤ constrainedThresholdS src c F ∧
        0 < src.T_V c) ∧
      IsGreatest (constrainedIntGapsS src c F) (constrainedIntThresholdS src c F) ∧
      ((constrainedDeltaBestIntS src c F = constrainedDeltaBestS src c F) ↔
        ∃ meas : SourceCrossingMeasure src (c / 12),
          meas.ν (F ∪ Ici (constrainedThresholdS src c F))ᶜ = 0 ∧ IsIntegerCounting meas.ν) ∧
      ((constrainedDeltaBestIntS src c F < constrainedDeltaBestS src c F) ↔
        ∀ meas : SourceCrossingMeasure src (c / 12),
          meas.ν (F ∪ Ici (constrainedThresholdS src c F))ᶜ = 0 →
          ∃ x ∈ meas.ν.support, ∀ n : ℕ, meas.ν {x} ≠ n)) ∧
    (∃ C c₂ : ℝ, 0 < C ∧ 0 < c₂ ∧ ∀ {c : ℝ}, c₂ ≤ c →
      IsGreatest (constrainedIntGapsS src c ∅) (constrainedIntThresholdS src c ∅) ∧
      0 ≤ src.T_V c - constrainedIntThresholdS src c ∅ ∧
      src.T_V c - constrainedIntThresholdS src c ∅ ≤
        C * (c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) *
          Real.exp (-((2 / 3 * Real.arsinh 1) * c + (π * Aopt / xiStar) * c ^ ((1 : ℝ) / 3)))) ∧
    (∃ C c₂ : ℝ, 0 < C ∧ 0 < c₂ ∧ ∀ {c : ℝ}, c₂ ≤ c →
      0 ≤ src.Delta_best c - constrainedDeltaBestIntS src c ∅ ∧
      src.Delta_best c - constrainedDeltaBestIntS src c ∅ ≤
        C * (c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) *
          Real.exp (-((2 / 3 * Real.arsinh 1) * c + (π * Aopt / xiStar) * c ^ ((1 : ℝ) / 3)))) ∧
    (∀ {r γ : ℝ}, 0 < r → r < |airyZero 1 - airyZero 2| → 2 * Real.pi * r / (3 * betaTip) < γ →
      ∀ {c : ℕ → ℝ}, Tendsto c atTop atTop → ∀ (ν_seq : ℕ → Measure ℝ),
        (∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure src (c n / 12),
          ν_seq n = meas.ν ∧ meas.ν (Ici (constrainedIntThresholdS src (c n) ∅))ᶜ = 0) →
        Tendsto (fun n => (ν_seq n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal /
            (2 * Real.sqrt xiStar * (2 * xiStar) ^ (src.w - 1) * src.ampl xiStar /
              (Real.sqrt 3 * betaTip) * airyNodeWeight 0 * (c n) ^ (-(1 / 6 : ℝ)) *
              Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n +
                (2 * Real.pi * |airyZero 1| / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
                (Real.pi / xiStar) * (src.T_V (c n) - TStar (c n)))))
          atTop (𝓝 1))

/-- Proof of Clause (b) of Corollary PM-S (`pmix:dominated`). -/
theorem pmix_dominated_clause_b (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) : PmixDominatedClauseB src hZ hA := by
  let C0 := CommonSource.ofCriterion src hZ hA
  refine
    { two_sided_o1 := pmix_o1_common C0
      weak_eq_strict := src_T_weak_eq_T_V C0
      duality_and_lp := fun {c} hc =>
        ⟨pmix_duality_common C0 hc, fun {F} hFc hF =>
          let hAt := C0.at_ (by linarith)
          ⟨ds_LP_compact_src hAt (T_V_pos_of_floor hAt) hFc hF,
            theorem_primal_full_src C0 hc hFc hF⟩⟩
      integer_obstr_and_main :=
        ⟨fun {c} hc {F} hFc hF hne =>
          let ⟨hpos, hmax, heq, _⟩ := int_obstr_a_src C0 hc hFc hF hne
          let ⟨_, hlt⟩ := int_obstr_a_primal_src C0 hc hFc hF hne
          ⟨hpos, hmax, heq, hlt⟩,
        int_main_threshold_src C0,
        int_main_gap_dominated src hZ hA,
        fun {r γ} hr hsep hγ {c} hc ν hν =>
          int_optimiser_first_cluster_src C0 hr hsep hγ hc ν hν⟩ }

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_dominated_clause_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_dominated_clause_b

end FormalResearch.ModularBootstrap.Mixtures
