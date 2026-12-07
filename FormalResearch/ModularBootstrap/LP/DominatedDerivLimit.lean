module

public import FormalResearch.ModularBootstrap.LP.DominatedReference
public import FormalResearch.ModularBootstrap.Duality.Primal.DominatedPrimal

/-!
# Theorem LP (`ds:LP`, (i)–(iii)) and compact-`F` equality for general dominated sources `(H_{w, λ})`

`CFT/modular_bootstrap/paper/dual_spectrum.tex`, Theorem LP (`ds:LP`, lines 237–258), and
`dual_spectrum_limit.tex`, Section `dsl:LPproof`, for every `D : DominatedSource` (arbitrary
finite real signed Borel measure `λ` on `[0, S_λ]` in the standing fixed-charge class `(H_{w, λ})`):

* `ds_LP_i_dom` (`LP.DominatedReference`): `(a) ⇔ (b)` for closed `X ⊆ [T₀, ∞)`, `T₀ > 0`, and
  `ds_LP_b_imp_a_dom` for every `X ⊆ ℝ`.
* `ds_LP_ii_dom`: for closed `F ⊆ [T₀, ∞)` (`T₀ > 0`) with `T_F^{[∞]} < ∞`,
  `T_F^{[∞]} = max {τ > 0 : ∃ crossing measure supported on F ∪ [τ, ∞)}`. (The paper's lower
  hypothesis `T₀ < T_F^{[∞]}` is redundant because `0 < T_V ≤ T_F^{[∞]}` always holds and `T₀` may
  be shrunk to `min T₀ (T_V / 2)`.)
* `ds_LP_compact_dom`: for every compact `F ⊂ (0, ∞)` (possibly empty),
  `T_F^{[∞]} = lim_N T_F^{[N]} = inf_P T_F^{[2P+1]} = T_F = max {τ > 0 : ∃ crossing measure on F ∪ [τ, ∞)}`
  (`dual_spectrum.tex`, Scope paragraph after `ds:LP`).
* `ds_LP_iii_dom`: unconditional `ds:LP`(iii) (`F = ∅` case of `ds_LP_compact_dom`, with no extra
  `0 < T_V` hypothesis since `D.T_V_pos_dom` is unconditional):
  `T_V = T_∅^{[∞]} = lim_N T_∅^{[N]} = inf_P T_∅^{[2P+1]} = max {τ > 0 : ∃ crossing measure on [τ, ∞)}`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ENNReal
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Duality
open FormalResearch.ModularBootstrap.FixedWeight

namespace FormalResearch.ModularBootstrap.LP

/-! ### Finite-order thresholds `T_F^{[N]}` and infinite-order limit `T_F^{[∞]}` -/

/-- `T_F^{[N]}` for a dominated source `D`: infimum of `τ > 0` for which a finite odd-Laguerre
test `p ∈ O_N` is feasible on `F ∪ [τ, ∞)` (`∞` if there is none). -/
noncomputable def thrND (D : DominatedSource) (F : Set ℝ) (N : ℕ) : ℝ≥0∞ :=
  ⨅ (τ : ℝ) (_ : 0 < τ ∧ ∃ p, OddFeasibleD D N (F ∪ Ici τ) p), ENNReal.ofReal τ

/-- Infinite-order derivative limit `T_F^{[∞]} = inf_N T_F^{[N]}` for `D : DominatedSource`. -/
noncomputable def thrInfD (D : DominatedSource) (F : Set ℝ) : ℝ≥0∞ :=
  ⨅ N : ℕ, thrND D F N

lemma thrND_le_of_feasible {D : DominatedSource} {F : Set ℝ} {N : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {p : ℝ → ℝ} (hp : OddFeasibleD D N (F ∪ Ici τ) p) :
    thrND D F N ≤ ENNReal.ofReal τ :=
  iInf₂_le τ ⟨hτ, p, hp⟩

lemma thrInfD_le_of_feasible {D : DominatedSource} {F : Set ℝ} {N : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {p : ℝ → ℝ} (hp : OddFeasibleD D N (F ∪ Ici τ) p) :
    thrInfD D F ≤ ENNReal.ofReal τ :=
  (iInf_le _ N).trans (thrND_le_of_feasible hτ hp)

lemma thrND_antitone (D : DominatedSource) (F : Set ℝ) : Antitone (thrND D F) := by
  intro M N hMN
  refine le_iInf₂ fun τ ⟨hτ0, p, hp⟩ => ?_
  exact thrND_le_of_feasible hτ0 (hp.mono_N hMN)

/-- A crossing measure carried by `F ∪ [τ, ∞)` forces `τ ≤ T_F^{[N]}` for every `N`. -/
lemma le_thrND_of_crossingMeasure {D : DominatedSource} {F : Set ℝ} {τ : ℝ}
    (meas : D.CrossingMeasure) (hν : meas.ν (F ∪ Ici τ)ᶜ = 0) (N : ℕ) :
    ENNReal.ofReal τ ≤ thrND D F N := by
  refine le_iInf₂ fun τ' ⟨_, p, hp⟩ => ?_
  by_contra hlt
  have hlt' : τ' < τ := by
    by_contra h
    exact hlt (ENNReal.ofReal_le_ofReal (not_lt.1 h))
  have hsub : F ∪ Ici τ ⊆ F ∪ Ici τ' := union_subset_union_right F (Ici_subset_Ici.2 hlt'.le)
  exact not_oddFeasibleD_of_crossingMeasure D meas hν N p (hp.mono_X hsub)

lemma not_oddFeasibleD_of_lt_thrInfD {D : DominatedSource} {F : Set ℝ} {τ : ℝ} (hτ : 0 < τ)
    (h : ENNReal.ofReal τ < thrInfD D F) (N : ℕ) (p : ℝ → ℝ) :
    ¬ OddFeasibleD D N (F ∪ Ici τ) p := fun hp =>
  absurd (thrInfD_le_of_feasible hτ hp) (not_le.2 h)

/-- Every constrained derivative limit is bounded below by `T_V > 0`. -/
lemma T_V_le_thrInfD (D : DominatedSource) (F : Set ℝ) :
    ENNReal.ofReal D.T_V ≤ thrInfD D F := by
  obtain ⟨meas, hν⟩ := D.exists_crossingMeasure_at_threshold isCompact_empty (empty_subset _)
    D.T_V_pos_dom
  rw [D.constrainedThreshold_empty, empty_union] at hν
  have hνF : meas.ν (F ∪ Ici D.T_V)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr subset_union_right) hν
  exact le_iInf fun N => le_thrND_of_crossingMeasure meas hνF N

/-! ### Decreasing-support compactness for `DominatedSource` and `ds:LP`(ii) -/

private lemma finsupp_sum_single_mul_lp (u : Finset (Ioi (0 : ℝ))) (lam : Ioi (0 : ℝ) → ℝ)
    (F : ℝ → ℝ) :
    (∑ i ∈ u, Finsupp.single i.1 (lam i)).sum (fun β c => c * F β) =
      ∑ i ∈ u, lam i * F i.1 := by
  classical
  induction u using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    set l := ∑ j ∈ s, Finsupp.single j.1 (lam j)
    have heq : (Finsupp.single i.1 (lam i) + l).sum (fun β c => c * F β) =
        (Finsupp.single i.1 (lam i)).sum (fun β c => c * F β) + l.sum (fun β c => c * F β) :=
      Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
    change (Finsupp.single i.1 (lam i) + l).sum (fun β c => c * F β) = lam i * F i.1 + _
    rw [heq, Finsupp.sum_single_index (zero_mul _)]
    exact congrArg (fun x => lam i * F i.1 + x) ih

private lemma support_sum_single_pos_lp (u : Finset (Ioi (0 : ℝ))) (lam : Ioi (0 : ℝ) → ℝ) :
    ∀ β ∈ (∑ i ∈ u, Finsupp.single i.1 (lam i)).support, 0 < β := by
  classical
  intro β hβ
  have hmem : β ∈ ⋃ i ∈ u, ((Finsupp.single i.1 (lam i)).support : Set ℝ) := by
    induction u using Finset.induction with
    | empty => simp at hβ
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi] at hβ
      rcases Finset.mem_union.1 (Finsupp.support_add hβ) with h1 | h2
      · exact Set.mem_biUnion (Finset.mem_insert_self i s) h1
      · obtain ⟨j, hj, hmem⟩ := Set.mem_iUnion₂.1 (ih h2)
        exact Set.mem_biUnion (Finset.mem_insert_of_mem hj) hmem
  obtain ⟨j, -, hjβ⟩ := Set.mem_iUnion₂.1 hmem
  have hsingle := Finsupp.support_single_subset hjβ
  rw [Finset.mem_singleton] at hsingle
  rw [hsingle]; exact j.2

private lemma gVac_sum_lp (D : DominatedSource) {ι : Type*} (s : Finset ι) (l : ι → ℝ)
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, D.TestClass (g i)) :
    D.gVac (fun t => ∑ i ∈ s, l i * g i t) = ∑ i ∈ s, l i * D.gVac (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [DominatedSource.gVac]
  | @insert a s ha ih =>
    have hsum : (fun t => ∑ i ∈ insert a s, l i * g i t) =
        fun t => l a * g a t + ∑ i ∈ s, l i * g i t := by
      ext t; rw [Finset.sum_insert ha]
    rw [hsum, Finset.sum_insert ha,
      D.gVac_add (D.testClass_smul _ (hg a (Finset.mem_insert_self a s)))
        (D.testClass_sum s l g fun i hi => hg i (Finset.mem_insert_of_mem hi)),
      D.gVac_smul, ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

/-- Decreasing-support attainment for `D : DominatedSource`: if no finite odd-Laguerre test is
feasible on `F ∪ [τ, ∞)` for every `τ ∈ [T₀, τs)`, there is a crossing measure carried by
`F ∪ [τs, ∞)`. -/
theorem exists_crossingMeasure_at_limit_dom (D : DominatedSource) {T₀ : ℝ} (hT₀ : 0 < T₀)
    {F : Set ℝ} (hFc : IsClosed F) (hF : F ⊆ Ici T₀) {τs : ℝ} (hτs : T₀ < τs)
    (hno : ∀ τ, T₀ ≤ τ → τ < τs → ∀ N p, ¬ OddFeasibleD D N (F ∪ Ici τ) p) :
    ∃ meas : D.CrossingMeasure, meas.ν (F ∪ Ici τs)ᶜ = 0 := by
  obtain ⟨β₁, hβ₁_pos, hβ₁_half, hvac_neg₁⟩ := D.exists_small_beta_gVac_neg
  obtain ⟨β₂, hβ₂_pos, hβ₂_half, hβ₂_t0⟩ := FixedWeight.exists_beta0 D.w hT₀
  set β₀ : ℝ := min β₁ β₂ with hβ₀def
  have hβ₀ : 0 < β₀ := lt_min hβ₁_pos hβ₂_pos
  have hβ₀2 : β₀ ≤ 1 / 2 := (min_le_left _ _).trans hβ₁_half
  have hβ₀1 : β₀ < 1 := by linarith only [hβ₀2]
  have ht0_le : t0Star D.w β₀ ≤ T₀ := by
    rw [t0Star_eq_t0 hβ₀ hβ₀1]
    calc FixedWeight.t0 D.w β₀ ≤ FixedWeight.t0 D.w β₂ :=
          FixedWeight.t0_mono D.w hβ₀ (min_le_right _ _) (by linarith only [hβ₂_half])
      _ = t0Star D.w β₂ := (t0Star_eq_t0 hβ₂_pos (by linarith only [hβ₂_half])).symm
      _ ≤ T₀ := hβ₂_t0
  have hvac_neg : ∀ {β : ℝ}, 0 < β → β ≤ β₀ → D.gVac (thermalDiff D.w β) < 0 := fun hβ hle =>
    hvac_neg₁ hβ (hle.trans (min_le_left _ _))
  have hC₀ : 0 < D.dualC0D β₀ := D.dualC0D_pos hβ₀ hvac_neg
  have hm_ge_all : ∀ t : ℝ, T₀ ≤ t → wStar D.a β₀ t ≤ FixedWeight.hMaj D.w D.a β₀ t := fun t ht =>
    FixedWeight.wStar_le_hMaj D.hw D.ha_pos hβ₀ hβ₀1 ht0_le ht
  -- Decreasing closed sets `X_n = F ∪ [τ_n, ∞)` with `τ_n ↑ τs`
  let τ : ℕ → ℝ := fun n => τs - (τs - T₀) / (n + 2)
  have hτ0 : ∀ n, T₀ ≤ τ n := fun n => by
    have h1 : (τs - T₀) / (n + 2) ≤ τs - T₀ :=
      div_le_self (by linarith only [hτs])
        (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith only [this])
    show T₀ ≤ τs - (τs - T₀) / (n + 2); linarith only [h1]
  have hτlt : ∀ n, τ n < τs := fun n => by
    have h1 : 0 < (τs - T₀) / (n + 2) :=
      div_pos (by linarith only [hτs])
        (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith only [this])
    show τs - (τs - T₀) / (n + 2) < τs; linarith only [h1]
  have hτmono : Monotone τ := monotone_nat_of_le_succ fun n => by
    show τs - (τs - T₀) / (n + 2) ≤ τs - (τs - T₀) / ((n + 1 : ℕ) + 2)
    have h1 : (τs - T₀) / (((n + 1 : ℕ) : ℝ) + 2) ≤ (τs - T₀) / (n + 2) := by
      refine div_le_div_of_nonneg_left (by linarith only [hτs])
        (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith only [this]) ?_
      push_cast; linarith only
    linarith only [h1]
  let X : ℕ → Set ℝ := fun n => F ∪ Ici (τ n)
  have hXc : ∀ n, IsClosed (X n) := fun n => hFc.union isClosed_Ici
  have hXa : Antitone X := fun m n hmn => union_subset_union_right F (Ici_subset_Ici.2 (hτmono hmn))
  have hX0 : X 0 ⊆ Ici T₀ := union_subset hF (Ici_subset_Ici.2 (hτ0 0))
  have hinter : (⋂ n, X n) = F ∪ Ici τs := by
    ext t
    simp only [mem_iInter, mem_union, mem_Ici, X]
    constructor
    · intro h
      by_cases htF : t ∈ F
      · exact Or.inl htF
      · refine Or.inr ?_
        have hτt : ∀ n, τ n ≤ t := fun n => (h n).resolve_left htF
        have htend : Tendsto τ atTop (𝓝 τs) := by
          have h0 : Tendsto (fun n : ℕ => (τs - T₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub h0
        exact le_of_tendsto htend (Eventually.of_forall hτt)
    · rintro (htF | htT) n
      · exact Or.inl htF
      · exact Or.inr ((hτlt n).le.trans htT)
  have hwpos : ∀ y : ℝ, 0 < wTilde D.a β₀ T₀ y := fun y => wTilde_pos D.ha_pos hβ₀ hT₀ y
  obtain ⟨ν, _, hsupp, hbud, hmom⟩ := farkas_separation (Y := ℝ) (I := Ioi (0 : ℝ))
    (continuous_wTilde (β₀ := β₀) D.ha_pos hT₀) hwpos hC₀ hXc hXa
    (fun β => continuous_fTilde D.w T₀ β.1)
    (fun β ε hε => fTilde_decay (w := D.w) D.ha_pos hβ₀ hT₀ β.2 hX0 ε hε)
    (a := fun β : Ioi (0 : ℝ) => -D.gVac (thermalDiff D.w β.1))
    (fun j u lam b hb hpos => by
      let l : ℝ →₀ ℝ := ∑ i ∈ u, Finsupp.single i.1 (lam i)
      have hl : ∀ β ∈ l.support, 0 < β := support_sum_single_pos_lp u lam
      let g : ℝ → ℝ := fun t => (∑ β ∈ l.support, l β * thermalDiff D.w β t) +
        b * FixedWeight.hMaj D.w D.a β₀ t
      have hg_tc : D.TestClass g :=
        D.testClass_add
          (D.testClass_sum l.support (fun β => l β) (fun β => thermalDiff D.w β)
            fun β hβ => D.thermalDiff_mem_TestClass (hl β hβ))
          (D.testClass_smul b (D.hMaj_mem_TestClass β₀))
      have hXj_sub : X j ⊆ Ici T₀ := (hXa (Nat.zero_le j)).trans hX0
      have hnn : ∀ t ∈ X j, 0 ≤ g t := fun t ht => by
        have htT : T₀ ≤ t := hXj_sub ht
        have ht0 : 0 ≤ t := hT₀.le.trans htT
        have hwpos' : 0 < wStar D.a β₀ t := wStar_pos D.ha_pos.le hβ₀ ht0
        have hmul := mul_nonneg (hpos t ht) hwpos'.le
        have hl_sum : (∑ β ∈ l.support, l β * thermalDiff D.w β t) =
            ∑ i ∈ u, lam i * thermalDiff D.w i.1 t :=
          finsupp_sum_single_mul_lp u lam (fun β => thermalDiff D.w β t)
        have hrhs_eq : (b + ∑ i ∈ u, lam i * (fTilde D.w T₀ i.1 t / wTilde D.a β₀ T₀ t)) *
              wStar D.a β₀ t =
            b * wStar D.a β₀ t + ∑ i ∈ u, lam i * thermalDiff D.w i.1 t := by
          rw [add_mul, Finset.sum_mul]; congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [wTilde_of_le htT, fTilde_of_le htT]; field_simp [hwpos'.ne']
        have hbw : b * wStar D.a β₀ t ≤ b * FixedWeight.hMaj D.w D.a β₀ t :=
          mul_le_mul_of_nonneg_left (hm_ge_all t htT) hb
        dsimp [g]; rw [hl_sum]; linarith only [hmul, hrhs_eq, hbw]
      -- `ds_LP_i_dom` gives a crossing measure on `X j`, which forces `D.gVac g ≤ 0` via FW-X(1)
      obtain ⟨meas_j, hν_j⟩ := exists_crossingMeasure_of_not_oddFeasibleD D hT₀ (hXc j) hXj_sub
        (hno (τ j) (hτ0 j) (hτlt j))
      have hvac_le : D.gVac g ≤ 0 := by
        obtain ⟨_, hle1⟩ := D.lemma_fwX_one_sided_dom meas_j hg_tc (T := τ j)
          fun t ht => hnn t (Or.inr ht)
        rw [D.restrict_Ici_eq_self meas_j] at hle1
        have hae : 0 ≤ᵐ[meas_j.ν] g :=
          (measure_eq_zero_iff_ae_notMem.1 hν_j).mono fun t ht =>
            hnn t (Set.notMem_compl_iff.1 ht)
        have h0 : 0 ≤ ∫ t, g t ∂meas_j.ν := integral_nonneg_of_ae hae
        linarith only [hle1, h0]
      have hgvac_eq : D.gVac g =
          (∑ i ∈ u, lam i * D.gVac (thermalDiff D.w i.1)) - b * D.dualC0D β₀ := by
        have hl_vac : (∑ β ∈ l.support, l β * D.gVac (thermalDiff D.w β)) =
            ∑ i ∈ u, lam i * D.gVac (thermalDiff D.w i.1) :=
          finsupp_sum_single_mul_lp u lam (fun β => D.gVac (thermalDiff D.w β))
        dsimp [g]
        rw [D.gVac_add
            (D.testClass_sum l.support (fun β => l β) (fun β => thermalDiff D.w β)
              fun β hβ => D.thermalDiff_mem_TestClass (hl β hβ))
            (D.testClass_smul b (D.hMaj_mem_TestClass β₀)),
          gVac_sum_lp D l.support (fun β => l β) (fun β => thermalDiff D.w β)
            fun β hβ => D.thermalDiff_mem_TestClass (hl β hβ),
          D.gVac_smul, hl_vac]
        unfold DominatedSource.dualC0D; ring
      have hsum_neg : (∑ i ∈ u, lam i * (-D.gVac (thermalDiff D.w i.1))) =
          -(∑ i ∈ u, lam i * D.gVac (thermalDiff D.w i.1)) := by
        simp_rw [mul_neg, Finset.sum_neg_distrib]
      rw [hsum_neg]; linarith only [hvac_le, hgvac_eq])
  rw [hinter] at hsupp
  have hsubT : F ∪ Ici τs ⊆ Ici T₀ := union_subset hF (Ici_subset_Ici.2 hτs.le)
  have hIci_compl : ν (Ici T₀)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hsubT) hsupp
  have haeT : ∀ᵐ t ∂ν, T₀ ≤ t := by
    have h := measure_eq_zero_iff_ae_notMem.1 hIci_compl
    exact h.mono fun t ht => Set.notMem_compl_iff.1 ht
  have hIio : ν (Iio 0) = 0 :=
    measure_mono_null (fun t ht => by
      change ¬ T₀ ≤ t; linarith only [hT₀, mem_Iio.1 ht]) hIci_compl
  have hw_int : Integrable (wTilde D.a β₀ T₀) ν := by
    refine ⟨(continuous_wTilde (β₀ := β₀) D.ha_pos hT₀).aestronglyMeasurable, ?_⟩
    have heq : (∫⁻ t, ‖wTilde D.a β₀ T₀ t‖ₑ ∂ν) = ∫⁻ t, ENNReal.ofReal (wTilde D.a β₀ T₀ t) ∂ν :=
      lintegral_congr_ae (Eventually.of_forall fun t => Real.eNorm_of_nonneg (hwpos t).le)
    unfold HasFiniteIntegral
    rw [heq]
    exact hbud.trans_lt ENNReal.ofReal_lt_top
  have hlap : ∀ {β : ℝ}, 0 < β → IntegrableOn (fun t => Real.exp (-2 * π * β * t)) (Ici 0) ν := by
    intro β hβ
    obtain ⟨C, _, hC⟩ := exp_le_const_wStar (a := D.a) (β₀ := β₀) D.ha_pos.le hβ₀ hβ
    refine (hw_int.const_mul C).integrableOn.mono'
      (by fun_prop : Continuous fun t : ℝ => Real.exp (-2 * π * β * t)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae haeT] with t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, wTilde_of_le ht]
    exact hC t (hT₀.le.trans ht)
  have hcross : ∀ {β : ℝ}, 0 < β →
      ∫ t in Ici (0 : ℝ), thermalDiff D.w β t ∂ν =
        ∫ t in Ioi (0 : ℝ), thermalDiff D.w β t * D.cardyDensity t := by
    intro β hβ
    have hIci_ae : ∀ᵐ t ∂ν, t ∈ Ici (0 : ℝ) := haeT.mono fun t ht => hT₀.le.trans ht
    rw [Measure.restrict_eq_self_of_ae_mem hIci_ae]
    have heq1 : ∫ t, thermalDiff D.w β t ∂ν = ∫ t, fTilde D.w T₀ β t ∂ν :=
      integral_congr_ae (haeT.mono fun t ht => (fTilde_of_le ht).symm)
    rw [heq1, (hmom ⟨β, hβ⟩).2]
    unfold DominatedSource.gVac DominatedSource.cardyDensity
    have heq2 : (fun t => thermalDiff D.w β t * (2 * π * D.cardyV t)) =
        fun t => (2 * π) * (thermalDiff D.w β t * D.cardyV t) := by ext t; ring
    rw [heq2, integral_const_mul]; ring
  exact ⟨⟨ν, hIio, hlap, hcross⟩, hsupp⟩

/-- **Theorem LP (`ds:LP`(ii))** for every general dominated source `D : DominatedSource`
(`(H_{w, λ})` of `dual_spectrum.tex`): for closed `F ⊆ [T₀, ∞)` with `T₀ > 0`, if
`T_F^{[∞]} < ∞`, then `T_F^{[∞]} = max {τ > 0 : ∃ crossing measure supported on F ∪ [τ, ∞)}`.
The paper's lower hypothesis `T₀ < T_F^{[∞]}` is redundant because `0 < T_V ≤ T_F^{[∞]}` holds
unconditionally. -/
theorem ds_LP_ii_dom (D : DominatedSource) {T₀ : ℝ} (hT₀ : 0 < T₀) {F : Set ℝ}
    (hFc : IsClosed F) (hF : F ⊆ Ici T₀) (hfin : thrInfD D F < ⊤) :
    IsGreatest {τ : ℝ | 0 < τ ∧ ∃ meas : D.CrossingMeasure,
      meas.ν (F ∪ Ici τ)ᶜ = 0} (thrInfD D F).toReal := by
  set τs := (thrInfD D F).toReal with hτs
  have hofr : ENNReal.ofReal τs = thrInfD D F := ENNReal.ofReal_toReal hfin.ne
  have hTV_pos : 0 < D.T_V := D.T_V_pos_dom
  have hTV_le : D.T_V ≤ τs := by
    have h1 := T_V_le_thrInfD D F
    rw [← hofr] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg)).1 h1
  have hτs_pos : 0 < τs := lt_of_lt_of_le hTV_pos hTV_le
  set T₀' : ℝ := min T₀ (D.T_V / 2) with hT₀'
  have hT₀'_pos : 0 < T₀' := lt_min hT₀ (half_pos hTV_pos)
  have hF' : F ⊆ Ici T₀' := hF.trans (Ici_subset_Ici.2 (min_le_left _ _))
  have hT₀'τ : T₀' < τs :=
    lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le (half_lt_self hTV_pos) hTV_le)
  refine ⟨⟨hτs_pos, ?_⟩, fun τ hτ => ?_⟩
  · refine exists_crossingMeasure_at_limit_dom D hT₀'_pos hFc hF' hT₀'τ fun τ h0 hlt N p => ?_
    refine not_oddFeasibleD_of_lt_thrInfD (lt_of_lt_of_le hT₀'_pos h0) ?_ N p
    rw [← hofr]
    exact (ENNReal.ofReal_lt_ofReal_iff hτs_pos).2 hlt
  · obtain ⟨hτ0, meas, hν⟩ := hτ
    have h1 : ENNReal.ofReal τ ≤ thrInfD D F :=
      le_iInf fun N => le_thrND_of_crossingMeasure meas hν N
    rw [← hofr] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hτs_pos.le).1 h1

/-! ### Compact-`F` equality and `ds:LP`(iii) -/

/-- **Theorem LP (`ds:LP`, Scope paragraph after Theorem LP, `dual_spectrum.tex` line 258)** for
every general dominated source `D : DominatedSource` and every compact `F ⊂ (0, ∞)` (possibly
empty): `T_F^{[∞]} = lim_N T_F^{[N]} = inf_P T_F^{[2P+1]} = T_F`, attained by a crossing measure
on `F ∪ [T_F, ∞)`. -/
theorem ds_LP_compact_dom (D : DominatedSource) {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0) :
    thrInfD D F = ENNReal.ofReal (D.constrainedThreshold F) ∧
    Tendsto (fun N => thrND D F N) atTop (𝓝 (ENNReal.ofReal (D.constrainedThreshold F))) ∧
    (⨅ P : ℕ, thrND D F (2 * P + 1)) = ENNReal.ofReal (D.constrainedThreshold F) ∧
    IsGreatest {τ : ℝ | 0 < τ ∧ ∃ meas : D.CrossingMeasure,
      meas.ν (F ∪ Ici τ)ᶜ = 0} (D.constrainedThreshold F) := by
  have hTV : 0 < D.T_V := D.T_V_pos_dom
  have hne := D.exists_feasible_of_compact hFc hF
  set TF : ℝ := D.constrainedThreshold F with hTF
  have hTF_pos : 0 < TF := lt_of_lt_of_le hTV (D.T_V_le_constrainedThreshold hne)
  obtain ⟨meas, hmeas⟩ := D.exists_crossingMeasure_at_threshold hFc hF hTV
  have hge : ∀ N, ENNReal.ofReal TF ≤ thrND D F N := fun N =>
    le_thrND_of_crossingMeasure meas hmeas N
  obtain ⟨m, hm_pos, hFm⟩ : ∃ m : ℝ, 0 < m ∧ F ⊆ Ici m := by
    rcases F.eq_empty_or_nonempty with rfl | hneF
    · exact ⟨1, one_pos, empty_subset _⟩
    · obtain ⟨m, hmF, hmin⟩ := hFc.exists_isMinOn hneF continuous_id.continuousOn
      exact ⟨m, hF hmF, fun t ht => isMinOn_iff.1 hmin t ht⟩
  have hle : thrInfD D F ≤ ENNReal.ofReal TF := by
    by_contra hlt
    obtain ⟨τ, _, hτ1, hτ2⟩ := ENNReal.lt_iff_exists_real_btwn.1 (not_le.1 hlt)
    have hTτ : TF < τ := (ENNReal.ofReal_lt_ofReal_iff'.1 hτ1).1
    have hτpos : 0 < τ := lt_trans hTF_pos hTτ
    have hno := not_oddFeasibleD_of_lt_thrInfD hτpos hτ2
    set T₀ : ℝ := min m τ
    have hT₀_pos : 0 < T₀ := lt_min hm_pos hτpos
    have hXsub : F ∪ Ici τ ⊆ Ici T₀ :=
      union_subset (hFm.trans (Ici_subset_Ici.2 (min_le_left _ _)))
        (Ici_subset_Ici.2 (min_le_right _ _))
    obtain ⟨m_meas, hm_meas⟩ := (ds_LP_i_dom D hT₀_pos (hFc.isClosed.union isClosed_Ici) hXsub).1 hno
    have hτ_le := D.le_constrainedThreshold_of_crossingMeasure_dom hne m_meas hm_meas
    linarith only [hTτ, hτ_le]
  have heq : thrInfD D F = ENNReal.ofReal TF := le_antisymm hle (le_iInf hge)
  refine ⟨heq, ?_, ?_, ?_⟩
  · rw [← heq]; exact tendsto_atTop_iInf (thrND_antitone D F)
  · refine le_antisymm ?_ (le_iInf fun P => hge _)
    rw [← heq]
    refine le_iInf fun N => (iInf_le _ N).trans ?_
    exact thrND_antitone D F (by omega)
  · refine ⟨⟨hTF_pos, meas, hmeas⟩, ?_⟩
    rintro τ ⟨_, m_meas, hm_meas⟩
    exact D.le_constrainedThreshold_of_crossingMeasure_dom hne m_meas hm_meas

/-- **Theorem LP (`ds:LP`(iii))** for every general dominated source `D : DominatedSource`
(`(H_{w, λ})` of `dual_spectrum.tex`): unconditionally at every charge in scope,
`T_V = T_∅^{[∞]} = lim_N T_∅^{[N]} = inf_P T_∅^{[2P+1]} = max {τ > 0 : ∃ crossing measure at gap τ}`. -/
theorem ds_LP_iii_dom (D : DominatedSource) :
    thrInfD D ∅ = ENNReal.ofReal D.T_V ∧
    Tendsto (fun N => thrND D ∅ N) atTop (𝓝 (ENNReal.ofReal D.T_V)) ∧
    (⨅ P : ℕ, thrND D ∅ (2 * P + 1)) = ENNReal.ofReal D.T_V ∧
    IsGreatest {τ : ℝ | 0 < τ ∧ ∃ meas : D.CrossingMeasure,
      meas.ν (Ici τ)ᶜ = 0} D.T_V := by
  have h := ds_LP_compact_dom D isCompact_empty (empty_subset _)
  rw [D.constrainedThreshold_empty] at h
  simpa only [empty_union] using h

/-! ### Closed `Prop` index matching `LP/Statements.lean` -/

/-- `ds:LP`(i) in the paper's general dominated-source class `(H_{w, λ})`. -/
def DsLPiDom : Prop :=
  ∀ (D : DominatedSource) {T₀ : ℝ}, 0 < T₀ → ∀ {X : Set ℝ}, IsClosed X → X ⊆ Ici T₀ →
    ((∀ N p, ¬ OddFeasibleD D N X p) ↔ ∃ meas : D.CrossingMeasure, meas.ν Xᶜ = 0)

theorem dsLPiDom_holds : DsLPiDom := fun D _ hT₀ _ hXc hX => ds_LP_i_dom D hT₀ hXc hX

/-- `ds:LP`(ii) in the paper's general dominated-source class `(H_{w, λ})`. -/
def DsLPiiDom : Prop :=
  ∀ (D : DominatedSource) {T₀ : ℝ}, 0 < T₀ → ∀ {F : Set ℝ}, IsClosed F → F ⊆ Ici T₀ →
    thrInfD D F < ⊤ →
    IsGreatest {τ : ℝ | 0 < τ ∧ ∃ meas : D.CrossingMeasure,
      meas.ν (F ∪ Ici τ)ᶜ = 0} (thrInfD D F).toReal

theorem dsLPiiDom_holds : DsLPiiDom := fun D _ hT₀ _ hFc hF hfin => ds_LP_ii_dom D hT₀ hFc hF hfin

/-- `ds:LP`(iii) in the paper's general dominated-source class `(H_{w, λ})`. -/
def DsLPiiiDom : Prop :=
  ∀ (D : DominatedSource),
    thrInfD D ∅ = ENNReal.ofReal D.T_V ∧
    Tendsto (fun N => thrND D ∅ N) atTop (𝓝 (ENNReal.ofReal D.T_V)) ∧
    (⨅ P : ℕ, thrND D ∅ (2 * P + 1)) = ENNReal.ofReal D.T_V ∧
    IsGreatest {τ : ℝ | 0 < τ ∧ ∃ meas : D.CrossingMeasure,
      meas.ν (Ici τ)ᶜ = 0} D.T_V

theorem dsLPiiiDom_holds : DsLPiiiDom := fun D => ds_LP_iii_dom D

/-- Scope paragraph after `ds:LP` (`dual_spectrum.tex`, line 258): `T_F^{[∞]} = T_F` for every
compact `F ⊂ (0, ∞)` and every `D : DominatedSource`. -/
def DsLPCompactDom : Prop :=
  ∀ (D : DominatedSource) {F : Set ℝ}, IsCompact F → F ⊆ Ioi 0 →
    thrInfD D F = ENNReal.ofReal (D.constrainedThreshold F) ∧
    Tendsto (fun N => thrND D F N) atTop (𝓝 (ENNReal.ofReal (D.constrainedThreshold F))) ∧
    (⨅ P : ℕ, thrND D F (2 * P + 1)) = ENNReal.ofReal (D.constrainedThreshold F) ∧
    IsGreatest {τ : ℝ | 0 < τ ∧ ∃ meas : D.CrossingMeasure,
      meas.ν (F ∪ Ici τ)ᶜ = 0} (D.constrainedThreshold F)

theorem dsLPCompactDom_holds : DsLPCompactDom := fun D _ hFc hF => ds_LP_compact_dom D hFc hF

/-! ### Axiom guards -/

/-- info: 'FormalResearch.ModularBootstrap.LP.ds_LP_ii_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.LP.ds_LP_ii_dom

/-- info: 'FormalResearch.ModularBootstrap.LP.ds_LP_iii_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.LP.ds_LP_iii_dom

/-- info: 'FormalResearch.ModularBootstrap.LP.ds_LP_compact_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.LP.ds_LP_compact_dom

/-- info: 'FormalResearch.ModularBootstrap.LP.dsLPiDom_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.LP.dsLPiDom_holds

/-- info: 'FormalResearch.ModularBootstrap.LP.dsLPiiDom_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.LP.dsLPiiDom_holds

/-- info: 'FormalResearch.ModularBootstrap.LP.dsLPiiiDom_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.LP.dsLPiiiDom_holds

/-- info: 'FormalResearch.ModularBootstrap.LP.dsLPCompactDom_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.LP.dsLPCompactDom_holds

end FormalResearch.ModularBootstrap.LP
