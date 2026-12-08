module

public import FormalResearch.ModularBootstrap.Integrality.Atom
public import FormalResearch.ModularBootstrap.Integrality.ChebFiltered
public import FormalResearch.ModularBootstrap.Integrality.IntMainShell
public import FormalResearch.ModularBootstrap.Integrality.IntegerObstruction
public import FormalResearch.ModularBootstrap.Integrality.ReserveMeasure

/-!
# The integrality gap bound (`int:main`, Theorem INT-3) at fixed weight `(H_w)`

`CFT/modular_bootstrap/paper/integrality.tex`, Theorem INT-3 (`int:main`), gap bound
`0 ≤ Δ_best^ℝ - Δ_best^ℤ ≤ C c̃^{17/6} (log c̃)^{-2} exp(-L(ξ_*) c̃ - Γ_* c̃^{1/3})`,
`L(ξ_*) = (2/3) arsinh 1`, `Γ_* = π A_opt/ξ_*`.

**Scope.**  Fixed-weight problems `(H_w)` (`prob : FixedWeightProblem`, integer weight `w ≥ 1`),
the gap bound only.  Not covered: positive mixtures and dominated sources (the reserve
`int:reserve` is formalised only at `(H_w)`), the five-term agreement for fixed `(w, Q)` (FIVE-W, `FiveTerm/IntMainFiveTerm`),
the Airy-rigidity and cluster-mass / exponential-concentration clauses (PA2:
`dsl:one-level-clusters`, `dsl:hb-mass`, `dsl:near-opt-mass`).  The constant `C` and the threshold
`c̃₂` are existential, as in the paper.

**Proof (the paper's).**  Put `η = C c̃^{17/6} (log c̃)^{-2} e^{-L c̃ - Γ_* c̃^{1/3}}` and
`T = T_V - η`.  `int:reserve` (`int_reserve_measure_const`) gives a crossing measure at gap `T` with
reserve `δ = κ_*^{res} c̃^{-1/3} η`; `int:atom` (`int_atom_fixedWeight_filtered`, the quadratic floor
`640 (M+1)²` of `int:cheb`, `cheb_filtered`) turns it into an integer-degeneracy crossing spectrum
at gap `T`, so `T ≤ T_ℤ ≤ T_V` (`int_obstr_a`).  The density floors of all shells follow from the
first-shell inequality (`first_shell_arith`, `shell_floor`), which uses `T_V = T_* + O(1)`
(`fixedWeight_T_V_sub_TStar_bounded`: `ctu:O1`, W-P6) and the Cardy lower bound
(`commonSource_cardyDensity_lower`).
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set Finset
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Bessel
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.Duality
open FormalResearch.ModularBootstrap.FixedWeight

/-- The quadratic Chebyshev floor `W(M) = 640 (M+1)²` is a sufficient moment floor
(`int:cheb`, `cheb_filtered`). -/
theorem sufficientMomentFloor_cheb_filtered :
    SufficientMomentFloor (fun M => 640 * ((M : ℝ) + 1) ^ 2) := by
  refine ⟨fun M => ?_, fun hM μ _ hsupp Ntot hN hfloor =>
    cheb_filtered hM hsupp hN le_rfl hfloor⟩
  have h : (1 : ℝ) ≤ (M : ℝ) + 1 := by have : (0 : ℝ) ≤ M := Nat.cast_nonneg M; linarith
  dsimp only
  nlinarith only [h]

/-- The `CommonSource` of a fixed-weight problem (as in `int_atom_fixedWeight`). -/
noncomputable def fixedWeightCommonSource (prob : FixedWeightProblem) : CommonSource :=
  { src := ShiftSource.ofProblem prob
    F := ⟨prob.m, prob.μ, prob.hμ, 1, one_pos⟩
    a₀ := max prob.totalShift 1
    at_ := fun {a} ha =>
      { pos := lt_of_lt_of_le one_pos ((le_max_right _ _).trans ha)
        shift := (ofProblem_shiftLE_iff prob).2 ((le_max_left _ _).trans ha)
        prob_shift := (le_max_left _ _).trans ha
        floor := fun _ _ => le_of_eq (by simp only [one_mul, ofProblem_cardyV]; rfl) } }

/-- **Theorem INT-1 (`int:atom`)** at fixed weight `(H_w)` with the quadratic floor `640 (M+1)²`
(`int:cheb`): the analogue of `int_atom_fixedWeight` for the paper's floor `C_filt (M+1)²`. -/
theorem int_atom_fixedWeight_filtered (prob : FixedWeightProblem) :
    ∃ K a₁ : ℝ, 0 < K ∧ max (max prob.totalShift 1) 24 ≤ a₁ ∧
      ∀ {a T δ : ℝ}, a₁ ≤ a → a / 8 ≤ T → 0 < δ → δ ≤ 1 →
        ∀ (meas : AdmissibleCrossingMeasure prob a), meas.ν (Ici T)ᶜ = 0 →
        (ENNReal.ofReal δ •
          (volume.withDensity fun t => ENNReal.ofReal (prob.cardyDensity a t)).restrict (Ici T) ≤
            meas.ν) →
        ∀ (M : ℕ → ℕ), (∀ k, 1 ≤ M k) →
          (∀ k : ℕ, 1 ≤ k →
            let B_prev := T + ((k - 1 : ℕ) : ℝ)
            let B_next := T + ((k + 1 : ℕ) : ℝ)
            let H_k := a + B_next + Real.log (1 / δ) + (prob.w : ℝ)
            let P_k := a * B_prev
            K * H_k / Real.log P_k ≤ (M k : ℝ)) →
          (∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, T + ((k - 1 : ℕ) : ℝ) ≤ s →
            640 * ((M k : ℝ) + 1) ^ 2 ≤ (δ / 8) * prob.cardyDensity a s) →
          ∃ measZ : AdmissibleCrossingMeasure prob a,
            measZ.ν (Ici T)ᶜ = 0 ∧ IsIntegerCounting measZ.ν := by
  obtain ⟨K, a₁, hK, ha₁, hmain⟩ :=
    int_atom_common (fixedWeightCommonSource prob) sufficientMomentFloor_cheb_filtered
  refine ⟨K, a₁, hK, ha₁, fun {a T δ} ha hT hδ0 hδ1 meas hsupp hres M hM1 hM_ord hM_fl => ?_⟩
  let smeas : SourceCrossingMeasure (fixedWeightCommonSource prob).src a :=
    { ν := meas.ν
      supp_nonneg := meas.supp_nonneg
      finite_laplace := meas.finite_laplace
      crossing := fun {β} hβ => by simpa [fixedWeightCommonSource] using meas.crossing hβ }
  obtain ⟨smeasZ, hsZ_supp, hsZ_cnt⟩ :=
    hmain ha hT hδ0 hδ1 smeas hsupp
      (by simpa only [fixedWeightCommonSource, ofProblem_cardyDensity] using hres) M hM1 hM_ord
      (by simpa only [fixedWeightCommonSource, ofProblem_cardyDensity] using hM_fl)
  exact ⟨⟨smeasZ.ν, smeasZ.supp_nonneg, smeasZ.finite_laplace,
    fun {β} hβ => by simpa [fixedWeightCommonSource] using smeasZ.crossing hβ⟩, hsZ_supp, hsZ_cnt⟩

/-- The uniform Cardy density lower bound `int:rho-lower` for a fixed-weight problem. -/
theorem fixedWeight_cardyDensity_lower (prob : FixedWeightProblem) :
    ∃ c_vac a_star : ℝ, 0 < c_vac ∧ 8 ≤ a_star ∧ ∀ {a t : ℝ}, a_star ≤ a → a / 8 ≤ t →
      c_vac * rhoLowerCore prob.w a t ≤ prob.cardyDensity a t := by
  obtain ⟨c_vac, a_star, hc, ha, h⟩ :=
    commonSource_cardyDensity_lower (fixedWeightCommonSource prob)
  exact ⟨c_vac, a_star, hc, (le_max_right _ _).trans ha, fun {a t} h1 h2 => by
    simpa only [fixedWeightCommonSource, ofProblem_cardyDensity, ofProblem_w] using h h1 h2⟩


/-- **Theorem INT-3 (`int:main`), gap bound, at fixed weight `(H_w)`.**  There are `C > 0` and
`c̃₂ > 0` (depending only on `prob`) such that for every `c̃ ≥ c̃₂`,
`0 ≤ Δ_best^ℝ(c̃) - Δ_best^ℤ(c̃) ≤ C c̃^{17/6} (log c̃)^{-2} exp(-L(ξ_*) c̃ - Γ_* c̃^{1/3})`
with `L(ξ_*) = (2/3) arsinh 1` and `Γ_* = π A_opt/ξ_*`.  Here
`Δ_best^ℝ = c̃/12 + T_V` (`FixedWeightProblem.Delta_best`) and
`Δ_best^ℤ = c̃/12 + sup{τ : ∃ integer-degeneracy crossing spectrum at gap τ}`
(`constrainedDeltaBestInt prob c̃ ∅`).  Scope: see the module docstring (gap bound at `(H_w)` only). -/
theorem int_main_gap (prob : FixedWeightProblem) :
    ∃ C c₂ : ℝ, 0 < C ∧ 0 < c₂ ∧ ∀ {c : ℝ}, c₂ ≤ c →
      0 ≤ prob.Delta_best c - constrainedDeltaBestInt prob c ∅ ∧
      prob.Delta_best c - constrainedDeltaBestInt prob c ∅ ≤
        C * (c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) *
          Real.exp (-((2 / 3 * Real.arsinh 1) * c + (π * Aopt / xiStar) * c ^ ((1 : ℝ) / 3))) := by
  obtain ⟨K, a₁, hK, ha₁, hatom⟩ := int_atom_fixedWeight_filtered prob
  obtain ⟨cv, a_star, hcv, ha8, hlow⟩ := fixedWeight_cardyDensity_lower prob
  obtain ⟨c₀B, B₀, hc₀B, hB₀, hTVbd⟩ := fixedWeight_T_V_sub_TStar_bounded prob
  obtain ⟨c_res, hc_res, hres⟩ := int_reserve_measure_const prob
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨C, c₃, hC, hc₃, hc₃1152, hmain⟩ := first_shell_arith prob.w (κ := kappaRes) (cv := cv)
    (K := K) (B₀ := B₀) (c₀ := c₀B) kappaRes_pos hcv hK.le hB₀.le
    (Tv := prob.T_V) (fun {c} hc => by simpa [TStar] using hTVbd hc)
  refine ⟨C, max (max c₃ c_res) (max (12 * a₁) (12 * a_star)), hC, ?_, fun {c} hc => ?_⟩
  · have h1 : 1152 ≤ max (max c₃ c_res) (max (12 * a₁) (12 * a_star)) :=
      hc₃1152.trans ((le_max_left _ _).trans (le_max_left _ _))
    linarith
  have hc₃c : c₃ ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hc_resc : c_res ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have ha₁c : 12 * a₁ ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have ha_starc : 12 * a_star ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  obtain ⟨hη0, hη1, hδ0, hδ1, hTa8, h9, hlam0, hfirst⟩ := hmain hc₃c
  have hc1152 : 1152 ≤ c := hc₃1152.trans hc₃c
  have hc_pos : 0 < c := by linarith
  have h12 : max 1 (12 * prob.totalShift) ≤ c := hc_res.trans hc_resc
  have hshift : 12 * prob.totalShift ≤ c := (le_max_right _ _).trans h12
  have hha : (0 : ℝ) < c / 12 / 8 := by positivity
  have hT_pos : 0 < prob.T_V c - intEta C c := by linarith
  have ha1 : a₁ ≤ c / 12 := by linarith
  obtain ⟨meas, hsupp, hresv⟩ := hres hc_resc hη0 hη1
  have hδeq : 2 * (1 - 1 / 2 : ℝ) * kappaRes * c ^ (-(1 / 3 : ℝ)) * intEta C c =
      intDelta kappaRes C c := by unfold intDelta; ring
  rw [hδeq] at hresv
  have hρ : ∀ s, prob.T_V c - intEta C c ≤ s →
      cv * rhoLowerCore prob.w (c / 12) s ≤ prob.cardyDensity (c / 12) s := fun s hs =>
    hlow (by linarith) (hTa8.trans hs)
  have hfloor := shell_floor prob.w (a := c / 12) (T := prob.T_V c - intEta C c)
    (δ := intDelta kappaRes C c) (K := K) (cv := cv) (ρ := prob.cardyDensity (c / 12))
    (by positivity) hT_pos hδ0 hδ1 hK.le hcv.le hρ h9 hlam0 hfirst
  have hord : ∀ k : ℕ, 1 ≤ k →
      K * (c / 12 + (prob.T_V c - intEta C c + ((k + 1 : ℕ) : ℝ)) +
        Real.log (1 / intDelta kappaRes C c) + (prob.w : ℝ)) /
          Real.log (c / 12 * (prob.T_V c - intEta C c + ((k - 1 : ℕ) : ℝ))) ≤
        ((shellOrder K (c / 12) (prob.T_V c - intEta C c) (intDelta kappaRes C c) prob.w k : ℕ) : ℝ) := by
    intro k _
    have := Nat.le_ceil (K * (c / 12 + (prob.T_V c - intEta C c + ((k + 1 : ℕ) : ℝ)) +
        Real.log (1 / intDelta kappaRes C c) + (prob.w : ℝ)) /
          Real.log (c / 12 * (prob.T_V c - intEta C c + ((k - 1 : ℕ) : ℝ))))
    unfold shellOrder
    push_cast at this ⊢
    linarith
  obtain ⟨measZ, hZsupp, hZint⟩ := hatom (a := c / 12) (T := prob.T_V c - intEta C c)
    (δ := intDelta kappaRes C c) ha1 hTa8 hδ0 hδ1 meas hsupp hresv
    (shellOrder K (c / 12) (prob.T_V c - intEta C c) (intDelta kappaRes C c) prob.w)
    (fun k => Nat.succ_le_succ (Nat.zero_le _)) hord hfloor
  have hgap : prob.T_V c - intEta C c ∈ constrainedIntGaps prob c ∅ :=
    ⟨hT_pos, measZ, by simpa using hZsupp, hZint⟩
  obtain ⟨⟨_, hTZle, _⟩, hgreat, -, -⟩ := int_obstr_a prob hc_pos hshift (F := ∅)
    isCompact_empty (empty_subset _) ⟨_, hgap⟩
  have h1 : prob.T_V c - intEta C c ≤ constrainedIntThreshold prob c ∅ := hgreat.2 hgap
  rw [constrainedThreshold_empty] at hTZle
  have hdiff : prob.Delta_best c - constrainedDeltaBestInt prob c ∅ =
      prob.T_V c - constrainedIntThreshold prob c ∅ := by
    rw [← constrainedDeltaBest_empty]
    unfold constrainedDeltaBest constrainedDeltaBestInt
    rw [constrainedThreshold_empty]; ring
  have hη_eq : intEta C c = C * (c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) *
      Real.exp (-((2 / 3 * Real.arsinh 1) * c + (π * Aopt / xiStar) * c ^ ((1 : ℝ) / 3))) := by
    unfold intEta; rw [intL_eq_arsinh]; rfl
  rw [hdiff]
  refine ⟨by linarith, ?_⟩
  rw [← hη_eq]
  linarith

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_atom_fixedWeight_filtered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_atom_fixedWeight_filtered

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_main_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_main_gap

end FormalResearch.ModularBootstrap.Integrality
