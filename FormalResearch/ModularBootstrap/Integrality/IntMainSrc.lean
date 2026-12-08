module

public import FormalResearch.ModularBootstrap.Integrality.Atom
public import FormalResearch.ModularBootstrap.Integrality.ChebFiltered
public import FormalResearch.ModularBootstrap.Integrality.IntMainShell
public import FormalResearch.ModularBootstrap.Integrality.IntegerObstructionSrc
public import FormalResearch.ModularBootstrap.Integrality.HBReserveMeasure
public import FormalResearch.ModularBootstrap.Integrality.HBReserveAiry
public import FormalResearch.ModularBootstrap.Mixtures.HBTheoremSeq
public import FormalResearch.ModularBootstrap.Mixtures.FloorSufficiency
public import FormalResearch.ModularBootstrap.Mixtures.SingleLevelMixture

/-!
# The sharp integrality gap bound (`int:main`, Theorem INT-3) for sources and positive mixtures

Source: `CFT/modular_bootstrap/paper/integrality.tex`, Theorem INT-3 (`int:main`, lines 492–531),
and `positive_mixtures.tex`, Theorem PM (`pmix:main`, clause (2), line 80) and Corollary PM-S
(`pmix:dominated`).

Adapts `Integrality.int_main_gap` (`Integrality/IntMain.lean`) from `FixedWeightProblem` `(H_w)` to
every `CommonSource` `(H_{w,λ})`, every Laplace-positive signed shift source of `pmix:dominated`,
and every positive finite mixture `M : MixtureData` `(H_{w,mix})` in the **original parameter
`c = n`**, with the sharp `int:main` prefactor and constants `C, c̃₂` depending **only on the fixed
vacuum data**:

`0 ≤ Δ_best^ℝ(c̃) - Δ_best^ℤ(c̃) ≤ C c̃^{17/6} (log c̃)^{-2} exp(-L(ξ_*) c̃ - Γ_* c̃^{1/3})`,

where `L(ξ_*) = (2/3) arsinh 1`, `Γ_* = π A_opt / ξ_*`, `Δ_best^ℝ(c̃) = c̃/12 + T_opt(c̃)`
(`ShiftSource.Delta_best`), and `Δ_best^ℤ(c̃) = c̃/12 + T_ℤ(c̃)` (`constrainedDeltaBestIntS · c̃ ∅`).

## Source-level replacements for the `FixedWeightProblem` inputs of `Integrality/IntMain.lean`

1. `int_atom_fixedWeight_filtered` ↦ `int_atom_common_filtered`: `int_atom_common`
   (`Integrality/Atom.lean`) instantiated at `sufficientMomentFloor_cheb_filtered` (`W(M) = 640(M+1)²`
   of `int:cheb`).
2. `fixedWeight_cardyDensity_lower` ↦ `commonSource_cardyDensity_lower`
   (`Integrality/AtomBounds.lean`).
3. `fixedWeight_T_V_sub_TStar_bounded` ↦ `commonSource_T_V_sub_TStar_bounded`, from `pmix_o1_common`
   (`Mixtures/SourceO1Lower.lean`).
4. `int_reserve_measure_const` ↦ `int_reserve_measure_const_src`, from `int_hb_reserve_measure`
   (`Integrality/HBReserveMeasure.lean`) at the canonical Airy datum `ShellHBData.airy`
   (`hbKappa_airy = kappaRes`, `hbPN_airy = 1/2`, `hbSiteSet_airy = ∅`, `HBSiteFamily.B_airy = T_V`).
5. `first_shell_arith` and `shell_floor` (`Integrality/IntMainShell.lean`) are already
   source-agnostic.
6. `int_obstr_a` ↦ `int_obstr_a_src` (`Integrality/IntegerObstructionSrc.lean`) at `F = ∅`.

For a positive finite mixture `M : MixtureData`, `int_main_threshold_src` is applied to
`M.rebase.commonSource` at `c' = c - 12 r_min`; both `T_V` and `T_ℤ` are invariant under rebasing
(`M.rebase_T_V`, `MixtureData.rebase_constrainedIntThresholdS`), and the fixed shift `12 r_min ≥ 0`
in `c'^{17/6} (log c')^{-2} exp(-L c' - Γ_* c'^{1/3})` is absorbed into the constant
`C = 4 C' exp(12 (L(ξ_*) + Γ_*) r_min)` depending only on `M`.

We also record the `exp(-γ c^{1/3})` corollary and the `int:main` first-cluster raw-mass asymptotic
for integer optimisers (`dsl:near-opt-mass` with the actual terminal offset `T_opt(c_n) - T_*(c_n)`,
`integrality.tex` line 500) for both `CommonSource` and `MixtureData`.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.Special
open FormalResearch.SignUncertainty
open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.Duality
open FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.Upper.Rigidity

/-! ### 1. Source-level inputs (`sufficientMomentFloor_cheb_filtered`, `fixedWeightCommonSource`,
`int:atom`, `pmix:o1`, and `int:reserve`) -/

/-- The quadratic Chebyshev floor `W(M) = 640 (M+1)²` is a sufficient moment floor
(`int:cheb`, `cheb_filtered`). -/
theorem sufficientMomentFloor_cheb_filtered :
    SufficientMomentFloor (fun M => 640 * ((M : ℝ) + 1) ^ 2) := by
  refine ⟨fun M => ?_, fun hM μ _ hsupp Ntot hN hfloor =>
    cheb_filtered hM hsupp hN le_rfl hfloor⟩
  have h : (1 : ℝ) ≤ (M : ℝ) + 1 := by have : (0 : ℝ) ≤ M := Nat.cast_nonneg M; linarith
  dsimp only
  nlinarith only [h]

/-- info: 'FormalResearch.ModularBootstrap.Integrality.sufficientMomentFloor_cheb_filtered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sufficientMomentFloor_cheb_filtered

/-- The `CommonSource` of a fixed-weight problem (`ShiftSource.ofProblem prob`). -/
noncomputable def fixedWeightCommonSource (prob : FixedWeightProblem) : CommonSource :=
  { src := ShiftSource.ofProblem prob
    F := ⟨prob.m, prob.μ, prob.hμ, 1, one_pos⟩
    a₀ := max prob.totalShift 1
    at_ := fun {a} ha =>
      { pos := lt_of_lt_of_le one_pos ((le_max_right _ _).trans ha)
        shift := (ofProblem_shiftLE_iff prob).2 ((le_max_left _ _).trans ha)
        prob_shift := (le_max_left _ _).trans ha
        floor := fun _ _ => le_of_eq (by simp only [one_mul, ofProblem_cardyV]; rfl) } }

/-- **Theorem INT-1 (`int:atom`)** for any `CommonSource` with the paper's quadratic Chebyshev floor
`W(M) = 640 (M + 1)²` (`int:cheb`, `sufficientMomentFloor_cheb_filtered`). -/
theorem int_atom_common_filtered (S : CommonSource) :
    ∃ K a₁ : ℝ, 0 < K ∧ max S.a₀ 24 ≤ a₁ ∧
      ∀ {a T δ : ℝ}, a₁ ≤ a → a / 8 ≤ T → 0 < δ → δ ≤ 1 →
        ∀ (meas : SourceCrossingMeasure S.src a), meas.ν (Ici T)ᶜ = 0 →
        (ENNReal.ofReal δ •
          (volume.withDensity fun t => ENNReal.ofReal (S.src.cardyDensity a t)).restrict (Ici T) ≤
            meas.ν) →
        ∀ (M : ℕ → ℕ), (∀ k, 1 ≤ M k) →
          (∀ k : ℕ, 1 ≤ k →
            let B_prev := T + ((k - 1 : ℕ) : ℝ)
            let B_next := T + ((k + 1 : ℕ) : ℝ)
            let H_k := a + B_next + Real.log (1 / δ) + (S.src.w : ℝ)
            let P_k := a * B_prev
            K * H_k / Real.log P_k ≤ (M k : ℝ)) →
          (∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, T + ((k - 1 : ℕ) : ℝ) ≤ s →
            640 * ((M k : ℝ) + 1) ^ 2 ≤ (δ / 8) * S.src.cardyDensity a s) →
          ∃ measZ : SourceCrossingMeasure S.src a,
            measZ.ν (Ici T)ᶜ = 0 ∧ IsIntegerCounting measZ.ν :=
  int_atom_common S sufficientMomentFloor_cheb_filtered

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_atom_common_filtered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_atom_common_filtered

/-- Two-sided `O(1)` bound `|T_V(c) - T_*(c)| ≤ B₀` for any `CommonSource` (`pmix:o1`,
`pmix_o1_common`). -/
theorem commonSource_T_V_sub_TStar_bounded (S : CommonSource) :
    ∃ c₀ B₀ : ℝ, max 1 (12 * S.a₀) ≤ c₀ ∧ 0 < B₀ ∧
      ∀ {c : ℝ}, c₀ ≤ c → |S.src.T_V c - TStar c| ≤ B₀ := by
  obtain ⟨c₁, Dm, Dp, hDm, hDp, h12, ho1⟩ := pmix_o1_common S
  refine ⟨max 1 c₁, max 1 (max Dm Dp), max_le_max le_rfl h12,
    lt_of_lt_of_le one_pos (le_max_left _ _), fun {c} hc => ?_⟩
  obtain ⟨hlo, hwk, hhi, -⟩ := ho1 ((le_max_right _ _).trans hc)
  have h1 : Dm ≤ max 1 (max Dm Dp) := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : Dp ≤ max 1 (max Dm Dp) := (le_max_right _ _).trans (le_max_right _ _)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- info: 'FormalResearch.ModularBootstrap.Integrality.commonSource_T_V_sub_TStar_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms commonSource_T_V_sub_TStar_bounded

/-- **Theorem INT-2 (`int:reserve` (b), constant-window ray reserve)** for any `CommonSource`,
derived from `int_hb_reserve_measure` at the canonical Airy datum `ShellHBData.airy`
(`hbKappa = kappaRes`, `hbPN = 1/2`, `hbSiteSet = ∅`, `B = T_V`). -/
theorem int_reserve_measure_const_src (S : CommonSource) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ c_res : ℝ, max 1 (12 * S.a₀) ≤ c_res ∧ ∀ {c : ℝ}, c_res ≤ c →
      ∀ {η : ℝ}, 0 < η → η ≤ 1 →
        ∃ meas : SourceCrossingMeasure S.src (c / 12),
          meas.ν (Ici (S.src.T_V c - η))ᶜ = 0 ∧
          ENNReal.ofReal (2 * (1 - ε) * kappaRes * c ^ (-(1 / 3 : ℝ)) * η) •
            (volume.withDensity fun t =>
              ENNReal.ofReal (S.src.cardyDensity (c / 12) t)).restrict (Ici (S.src.T_V c - η)) ≤
            meas.ν := by
  let F : HBSiteFamily ShellHBData.airy :=
    ⟨fun _ _ => 0, fun _ hz hzt => (airy_no_site hz hzt).elim⟩
  have hlim : Tendsto (fun c : ℝ => c ^ ((1 : ℝ) / 3)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hHo : (fun _ : ℝ => (1 : ℝ)) =o[atTop] fun c : ℝ => c ^ ((1 : ℝ) / 3) :=
    Asymptotics.isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp hlim))
  obtain ⟨c₀, hc₀⟩ := eventually_atTop.1 (int_hb_reserve_measure S ShellHBData.airy F hε0 hε1 hHo)
  have hkp : hbKappa ShellHBData.airy / hbPN ShellHBData.airy = 2 * kappaRes := by
    rw [hbKappa_airy, hbPN_airy]; ring
  refine ⟨max (max 1 (12 * S.a₀)) c₀, le_max_left _ _, fun {c} hc {η} hη0 hη1 => ?_⟩
  obtain ⟨meas, hsupp, hray⟩ := hc₀ c ((le_max_right _ _).trans hc) η hη0 hη1
  rw [hbSiteSet_airy, empty_union, F.B_airy S c] at hsupp
  rw [F.B_airy S c, hkp] at hray
  refine ⟨meas, hsupp, ?_⟩
  have heq : 2 * (1 - ε) * kappaRes * c ^ (-(1 / 3 : ℝ)) * η =
      (1 - ε) * (2 * kappaRes) * (c ^ (-(1 / 3 : ℝ)) * η) := by ring
  rw [heq]
  exact hray

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_reserve_measure_const_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_reserve_measure_const_src

/-! ### 2. Theorem INT-3 (`int:main`), sharp gap bound for `CommonSource` and `pmix:dominated` -/

/-- **Theorem INT-3 (`int:main`), threshold and attainment form for `CommonSource` `(H_{w,λ})`.**
There exist constants `C > 0` and `c̃₂ > 0` depending **only on the fixed source data `S`** such
that for every `c̃ ≥ c̃₂`, the supremal integer gap `T_ℤ(c̃) = constrainedIntThresholdS S.src c̃ ∅`
is attained by an integer-degeneracy crossing spectrum (`IsGreatest`), and
`0 ≤ T_V(c̃) - T_ℤ(c̃) ≤ C c̃^{17/6} (log c̃)^{-2} exp(-L(ξ_*) c̃ - Γ_* c̃^{1/3})`
with `L(ξ_*) = (2/3) arsinh 1` and `Γ_* = π A_opt / ξ_*`. -/
theorem int_main_threshold_src (S : CommonSource) :
    ∃ C c₂ : ℝ, 0 < C ∧ 0 < c₂ ∧ ∀ {c : ℝ}, c₂ ≤ c →
      IsGreatest (constrainedIntGapsS S.src c ∅) (constrainedIntThresholdS S.src c ∅) ∧
      0 ≤ S.src.T_V c - constrainedIntThresholdS S.src c ∅ ∧
      S.src.T_V c - constrainedIntThresholdS S.src c ∅ ≤
        C * (c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) *
          Real.exp (-((2 / 3 * Real.arsinh 1) * c + (π * Aopt / xiStar) * c ^ ((1 : ℝ) / 3))) := by
  obtain ⟨K, a₁, hK, _, hatom⟩ := int_atom_common_filtered S
  obtain ⟨cv, a_star, hcv, _, hlow⟩ := commonSource_cardyDensity_lower S
  obtain ⟨c₀B, B₀, _, hB₀, hTVbd⟩ := commonSource_T_V_sub_TStar_bounded S
  obtain ⟨c_res, hc_res, hres⟩ := int_reserve_measure_const_src S
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨C, c₃, hC, hc₃, hc₃1152, hmain⟩ := first_shell_arith S.src.w (κ := kappaRes) (cv := cv)
    (K := K) (B₀ := B₀) (c₀ := c₀B) kappaRes_pos hcv hK.le hB₀.le
    (Tv := S.src.T_V) (fun {c} hc => by simpa [TStar] using hTVbd hc)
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
  have h12 : 12 * S.a₀ ≤ c := (le_max_right _ _).trans (hc_res.trans hc_resc)
  have hha : (0 : ℝ) < c / 12 / 8 := by positivity
  have hT_pos : 0 < S.src.T_V c - intEta C c := by linarith
  have ha1 : a₁ ≤ c / 12 := by linarith
  obtain ⟨meas, hsupp, hresv⟩ := hres hc_resc hη0 hη1
  have hδeq : 2 * (1 - 1 / 2 : ℝ) * kappaRes * c ^ (-(1 / 3 : ℝ)) * intEta C c =
      intDelta kappaRes C c := by unfold intDelta; ring
  rw [hδeq] at hresv
  have hρ : ∀ s, S.src.T_V c - intEta C c ≤ s →
      cv * rhoLowerCore S.src.w (c / 12) s ≤ S.src.cardyDensity (c / 12) s := fun s hs =>
    hlow (by linarith) (hTa8.trans hs)
  have hfloor := shell_floor S.src.w (a := c / 12) (T := S.src.T_V c - intEta C c)
    (δ := intDelta kappaRes C c) (K := K) (cv := cv) (ρ := S.src.cardyDensity (c / 12))
    (by positivity) hT_pos hδ0 hδ1 hK.le hcv.le hρ h9 hlam0 hfirst
  have hord : ∀ k : ℕ, 1 ≤ k →
      K * (c / 12 + (S.src.T_V c - intEta C c + ((k + 1 : ℕ) : ℝ)) +
        Real.log (1 / intDelta kappaRes C c) + (S.src.w : ℝ)) /
          Real.log (c / 12 * (S.src.T_V c - intEta C c + ((k - 1 : ℕ) : ℝ))) ≤
        ((shellOrder K (c / 12) (S.src.T_V c - intEta C c)
          (intDelta kappaRes C c) S.src.w k : ℕ) : ℝ) := by
    intro k _
    have := Nat.le_ceil (K * (c / 12 + (S.src.T_V c - intEta C c + ((k + 1 : ℕ) : ℝ)) +
        Real.log (1 / intDelta kappaRes C c) + (S.src.w : ℝ)) /
          Real.log (c / 12 * (S.src.T_V c - intEta C c + ((k - 1 : ℕ) : ℝ))))
    unfold shellOrder
    push_cast at this ⊢
    linarith
  obtain ⟨measZ, hZsupp, hZint⟩ := hatom (a := c / 12) (T := S.src.T_V c - intEta C c)
    (δ := intDelta kappaRes C c) ha1 hTa8 hδ0 hδ1 meas hsupp hresv
    (shellOrder K (c / 12) (S.src.T_V c - intEta C c) (intDelta kappaRes C c) S.src.w)
    (fun k => Nat.succ_le_succ (Nat.zero_le _)) hord hfloor
  have hgap : S.src.T_V c - intEta C c ∈ constrainedIntGapsS S.src c ∅ :=
    ⟨hT_pos, measZ, by simpa using hZsupp, hZint⟩
  obtain ⟨⟨_, hTZle, _⟩, hgreat, -, -⟩ := int_obstr_a_src S h12 (F := ∅)
    isCompact_empty (empty_subset _) ⟨_, hgap⟩
  have h1 : S.src.T_V c - intEta C c ≤ constrainedIntThresholdS S.src c ∅ := hgreat.2 hgap
  rw [constrainedThresholdS_empty] at hTZle
  have hη_eq : intEta C c = C * (c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) *
      Real.exp (-((2 / 3 * Real.arsinh 1) * c + (π * Aopt / xiStar) * c ^ ((1 : ℝ) / 3))) := by
    unfold intEta; rw [intL_eq_arsinh]; rfl
  refine ⟨hgreat, by linarith, ?_⟩
  rw [← hη_eq]
  linarith

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_main_threshold_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_main_threshold_src

/-- **Theorem INT-3 (`int:main`), gap bound (`int:main-eq`) for `CommonSource` `(H_{w,λ})`.**
There exist `C > 0` and `c̃₂ > 0` (depending **only on the fixed vacuum data `S`**) such that for
every `c̃ ≥ c̃₂`,
`0 ≤ Δ_best^ℝ(c̃) - Δ_best^ℤ(c̃) ≤ C c̃^{17/6} (log c̃)^{-2} exp(-L(ξ_*) c̃ - Γ_* c̃^{1/3})`,
where `Δ_best^ℝ(c̃) = c̃/12 + T_V(c̃)` (`ShiftSource.Delta_best`) and
`Δ_best^ℤ(c̃) = c̃/12 + sup{τ > 0 : ∃ integer-degeneracy crossing spectrum at gap τ}`
(`constrainedDeltaBestIntS S.src c̃ ∅`). Mirrors `Integrality.int_main_gap` verbatim. -/
theorem int_main_gap_src (S : CommonSource) :
    ∃ C c₂ : ℝ, 0 < C ∧ 0 < c₂ ∧ ∀ {c : ℝ}, c₂ ≤ c →
      0 ≤ S.src.Delta_best c - constrainedDeltaBestIntS S.src c ∅ ∧
      S.src.Delta_best c - constrainedDeltaBestIntS S.src c ∅ ≤
        C * (c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) *
          Real.exp (-((2 / 3 * Real.arsinh 1) * c + (π * Aopt / xiStar) * c ^ ((1 : ℝ) / 3))) := by
  obtain ⟨C, c₂, hC, hc₂, h⟩ := int_main_threshold_src S
  refine ⟨C, c₂, hC, hc₂, fun {c} hc => ?_⟩
  obtain ⟨-, h0, hle⟩ := h hc
  have hdiff : S.src.Delta_best c - constrainedDeltaBestIntS S.src c ∅ =
      S.src.T_V c - constrainedIntThresholdS S.src c ∅ := by
    unfold ShiftSource.Delta_best constrainedDeltaBestIntS; ring
  rw [hdiff]
  exact ⟨h0, hle⟩

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_main_gap_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_main_gap_src

/-- **Theorem INT-3 (`int:main`), gap bound (`int:main-eq`) for uniformly dominated signed shift
sources (`pmix:dominated`)**: for any compactly supported finite signed shift source
`src : ShiftSource` with `src.zeroMass > 0` and `src.ampl x > 0` (`x > 0`), there exist `C > 0`
and `c̃₂ > 0` (depending **only on the fixed source data `(src, hZ, hA)`**) such that (`int:main-eq`)
holds for every `c̃ ≥ c̃₂`. -/
theorem int_main_gap_dominated (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) :
    ∃ C c₂ : ℝ, 0 < C ∧ 0 < c₂ ∧ ∀ {c : ℝ}, c₂ ≤ c →
      0 ≤ src.Delta_best c - constrainedDeltaBestIntS src c ∅ ∧
      src.Delta_best c - constrainedDeltaBestIntS src c ∅ ≤
        C * (c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) *
          Real.exp (-((2 / 3 * Real.arsinh 1) * c + (π * Aopt / xiStar) * c ^ ((1 : ℝ) / 3))) :=
  int_main_gap_src (CommonSource.ofCriterion src hZ hA)

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_main_gap_dominated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_main_gap_dominated

/-! ### 3. Rebase transport to positive finite mixtures `M : MixtureData` (`pmix:main` (2)) -/

/-- Shifting the charge argument `c' = c - Δ` (`0 ≤ Δ`) in the `int:main` rate envelope absorbs
into the constant factor `4 exp((L(ξ_*) + Γ_*) Δ)` for `c ≥ max(2Δ, max 4 (Δ + 1))`. -/
private lemma int_main_rate_shift_le {c Δ : ℝ} (hΔ : 0 ≤ Δ) (hc2Δ : 2 * Δ ≤ c) (hc4 : 4 ≤ c) :
    ((c - Δ) ^ ((17 : ℝ) / 6) / (Real.log (c - Δ)) ^ 2) *
        Real.exp (-((2 / 3 * Real.arsinh 1) * (c - Δ) +
          (π * Aopt / xiStar) * (c - Δ) ^ ((1 : ℝ) / 3))) ≤
      (4 * Real.exp (((2 / 3 * Real.arsinh 1) + (π * Aopt / xiStar)) * Δ)) *
        ((c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) *
          Real.exp (-((2 / 3 * Real.arsinh 1) * c + (π * Aopt / xiStar) * c ^ ((1 : ℝ) / 3)))) := by
  have hc_pos : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hc'_ge : c / 2 ≤ c - Δ := by linarith
  have hc'_pos : 0 < c - Δ := by linarith
  have hlogc_pos : 0 < Real.log c := Real.log_pos (by linarith)
  have hsq : c ≤ (c - Δ) ^ 2 := by nlinarith
  have hlog_le : Real.log c ≤ 2 * Real.log (c - Δ) := by
    have h1 := Real.log_le_log hc_pos hsq
    rw [Real.log_pow] at h1
    push_cast at h1
    exact h1
  have hlogc'_pos : 0 < Real.log (c - Δ) := by linarith
  have hlog2_le : (Real.log c) ^ 2 ≤ 4 * (Real.log (c - Δ)) ^ 2 := by
    calc (Real.log c) ^ 2 ≤ (2 * Real.log (c - Δ)) ^ 2 :=
          pow_le_pow_left₀ hlogc_pos.le hlog_le 2
      _ = 4 * (Real.log (c - Δ)) ^ 2 := by ring
  have hpow_le : (c - Δ) ^ ((17 : ℝ) / 6) ≤ c ^ ((17 : ℝ) / 6) :=
    Real.rpow_le_rpow hc'_pos.le (by linarith) (by norm_num)
  have hrat_le : (c - Δ) ^ ((17 : ℝ) / 6) / (Real.log (c - Δ)) ^ 2 ≤
      4 * (c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) := by
    have hlc2 : 0 < (Real.log c) ^ 2 := pow_pos hlogc_pos 2
    have hlc'2 : 0 < (Real.log (c - Δ)) ^ 2 := pow_pos hlogc'_pos 2
    rw [div_le_iff₀ hlc'2]
    calc (c - Δ) ^ ((17 : ℝ) / 6)
        ≤ c ^ ((17 : ℝ) / 6) := hpow_le
      _ = (c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) * (Real.log c) ^ 2 := by
          rw [div_mul_cancel₀ _ hlc2.ne']
      _ ≤ (c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) * (4 * (Real.log (c - Δ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hlog2_le (by positivity)
      _ = 4 * (c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) * (Real.log (c - Δ)) ^ 2 := by ring
  set x : ℝ := c ^ ((1 : ℝ) / 3)
  set y : ℝ := (c - Δ) ^ ((1 : ℝ) / 3)
  have hx1 : 1 ≤ x := Real.one_le_rpow hc1 (by norm_num)
  have hy0 : 0 ≤ y := Real.rpow_nonneg hc'_pos.le _
  have hyx : y ≤ x := Real.rpow_le_rpow hc'_pos.le (by linarith) (by norm_num)
  have hx3 : x ^ 3 = c := rpow_third_cube hc_pos.le
  have hy3 : y ^ 3 = c - Δ := rpow_third_cube hc'_pos.le
  have hxy_le : x - y ≤ Δ := by
    have hquad : 1 ≤ x ^ 2 + x * y + y ^ 2 := by
      nlinarith [sq_nonneg y, mul_nonneg (by linarith : (0 : ℝ) ≤ x) hy0]
    have hfac : (x - y) * (x ^ 2 + x * y + y ^ 2) = Δ := by
      calc (x - y) * (x ^ 2 + x * y + y ^ 2) = x ^ 3 - y ^ 3 := by ring
        _ = Δ := by linarith [hx3, hy3]
    nlinarith
  have hG_pos : 0 < π * Aopt / xiStar := by
    have := Aopt_pos'; have := xiStar_pos; positivity
  have hexp_le :
      Real.exp (-((2 / 3 * Real.arsinh 1) * (c - Δ) + (π * Aopt / xiStar) * y)) ≤
        Real.exp (((2 / 3 * Real.arsinh 1) + (π * Aopt / xiStar)) * Δ) *
          Real.exp (-((2 / 3 * Real.arsinh 1) * c + (π * Aopt / xiStar) * x)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : (π * Aopt / xiStar) * (x - y) ≤ (π * Aopt / xiStar) * Δ :=
      mul_le_mul_of_nonneg_left hxy_le hG_pos.le
    linarith
  calc ((c - Δ) ^ ((17 : ℝ) / 6) / (Real.log (c - Δ)) ^ 2) *
        Real.exp (-((2 / 3 * Real.arsinh 1) * (c - Δ) + (π * Aopt / xiStar) * y))
      ≤ (4 * (c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2)) *
          (Real.exp (((2 / 3 * Real.arsinh 1) + (π * Aopt / xiStar)) * Δ) *
            Real.exp (-((2 / 3 * Real.arsinh 1) * c + (π * Aopt / xiStar) * x))) :=
        mul_le_mul hrat_le hexp_le (Real.exp_nonneg _) (by positivity)
    _ = (4 * Real.exp (((2 / 3 * Real.arsinh 1) + (π * Aopt / xiStar)) * Δ)) *
          ((c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) *
            Real.exp (-((2 / 3 * Real.arsinh 1) * c + (π * Aopt / xiStar) * x))) := by ring

private lemma rebase_intGapsS_eq (M : MixtureData) (c : ℝ) (F : Set ℝ) :
    constrainedIntGapsS M.rebase.toSource (c - 12 * M.rmin) F =
      constrainedIntGapsS M.toSource c F := by
  ext τ
  simp only [constrainedIntGapsS, mem_ofPred_eq]
  rw [M.rebase_charge c]
  exact and_congr_right fun _ =>
    ⟨fun ⟨m, hm⟩ => ⟨crossingMeasure_of_rebase M m, hm⟩,
      fun ⟨m, hm⟩ => ⟨rebase_crossingMeasure M m, hm⟩⟩

private lemma rebase_intThresholdS_eq (M : MixtureData) (c : ℝ) (F : Set ℝ) :
    constrainedIntThresholdS M.rebase.toSource (c - 12 * M.rmin) F =
      constrainedIntThresholdS M.toSource c F := by
  unfold constrainedIntThresholdS
  rw [rebase_intGapsS_eq]

/-- **Theorem INT-3 (`int:main`), threshold and attainment form for positive finite mixtures
`(H_{w,mix})` (`pmix:main` (2))**, in the original parameter `c = n`.  There exist constants
`C > 0` and `c₂ > 0` depending **only on the fixed mixture data `M`** such that for every `c ≥ c₂`,
the supremal integer gap `T_int,mix(c) = constrainedIntThresholdS M.toSource c ∅` is attained by an
integer-degeneracy mixed crossing spectrum (`IsGreatest`), and
`0 ≤ T_mix(c) - T_int,mix(c) ≤ C c^{17/6} (log c)^{-2} exp(-L(ξ_*) c - Γ_* c^{1/3})`. -/
theorem int_main_threshold_mixture (M : MixtureData) :
    ∃ C c₂ : ℝ, 0 < C ∧ 0 < c₂ ∧ ∀ {c : ℝ}, c₂ ≤ c →
      IsGreatest (constrainedIntGapsS M.toSource c ∅) (constrainedIntThresholdS M.toSource c ∅) ∧
      0 ≤ M.toSource.T_V c - constrainedIntThresholdS M.toSource c ∅ ∧
      M.toSource.T_V c - constrainedIntThresholdS M.toSource c ∅ ≤
        C * (c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) *
          Real.exp (-((2 / 3 * Real.arsinh 1) * c + (π * Aopt / xiStar) * c ^ ((1 : ℝ) / 3))) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  obtain ⟨C', c₂', hC', hc₂', hsrc⟩ := int_main_threshold_src (M.rebase.commonSource hi₀)
  set Δ : ℝ := 12 * M.rmin
  have hΔ : 0 ≤ Δ := by dsimp [Δ]; linarith [M.rmin_nonneg]
  set Kexp : ℝ := 4 * Real.exp (((2 / 3 * Real.arsinh 1) + (π * Aopt / xiStar)) * Δ)
  have hKexp : 0 < Kexp := by dsimp [Kexp]; positivity
  refine ⟨C' * Kexp, max (c₂' + Δ) (max (2 * Δ) 4), mul_pos hC' hKexp, ?_, fun {c} hc => ?_⟩
  · exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4)
      ((le_max_right _ _).trans (le_max_right _ _))
  have hc'2 : c₂' ≤ c - Δ := by
    have : c₂' + Δ ≤ c := (le_max_left _ _).trans hc
    linarith
  have hc2Δ : 2 * Δ ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hc4 : 4 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  obtain ⟨hgreat, h0, hle⟩ := hsrc hc'2
  have hG : constrainedIntGapsS (M.rebase.commonSource hi₀).src (c - Δ) ∅ =
      constrainedIntGapsS M.toSource c ∅ :=
    rebase_intGapsS_eq M c ∅
  have hI : constrainedIntThresholdS (M.rebase.commonSource hi₀).src (c - Δ) ∅ =
      constrainedIntThresholdS M.toSource c ∅ :=
    rebase_intThresholdS_eq M c ∅
  have hTV : (M.rebase.commonSource hi₀).src.T_V (c - Δ) = M.toSource.T_V c :=
    M.rebase_T_V c
  rw [hG, hI] at hgreat
  rw [hI, hTV] at h0 hle
  refine ⟨hgreat, h0, ?_⟩
  have hshift := int_main_rate_shift_le hΔ hc2Δ hc4
  calc M.toSource.T_V c - constrainedIntThresholdS M.toSource c ∅
      ≤ C' * (((c - Δ) ^ ((17 : ℝ) / 6) / (Real.log (c - Δ)) ^ 2) *
          Real.exp (-((2 / 3 * Real.arsinh 1) * (c - Δ) +
            (π * Aopt / xiStar) * (c - Δ) ^ ((1 : ℝ) / 3)))) := by
        linarith
    _ ≤ C' * (Kexp * ((c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) *
          Real.exp (-((2 / 3 * Real.arsinh 1) * c + (π * Aopt / xiStar) * c ^ ((1 : ℝ) / 3))))) :=
        mul_le_mul_of_nonneg_left hshift hC'.le
    _ = (C' * Kexp) * (c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) *
          Real.exp (-((2 / 3 * Real.arsinh 1) * c + (π * Aopt / xiStar) * c ^ ((1 : ℝ) / 3))) := by
        ring

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_main_threshold_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_main_threshold_mixture

/-- **Theorem INT-3 (`int:main`), sharp gap bound (`int:main-eq`) for positive finite mixtures
`(H_{w,mix})` (`pmix:main`, clause (2))**, in the original parameter `c = n`.  There exist `C > 0`
and `c₂ > 0` (depending **only on the fixed mixture data `M`**) such that for every `c ≥ c₂`,
`0 ≤ Δ_best^ℝ(c) - Δ_best^ℤ(c) ≤ C c^{17/6} (log c)^{-2} exp(-L(ξ_*) c - Γ_* c^{1/3})`,
where `Δ_best^ℝ(c) = c/12 + T_mix(c)` (`M.toSource.Delta_best c`) and
`Δ_best^ℤ(c) = c/12 + sup{τ > 0 : ∃ integer-degeneracy mixed crossing spectrum at gap τ}`
(`constrainedDeltaBestIntS M.toSource c ∅`). -/
theorem int_main_gap_mixture (M : MixtureData) :
    ∃ C c₂ : ℝ, 0 < C ∧ 0 < c₂ ∧ ∀ {c : ℝ}, c₂ ≤ c →
      0 ≤ M.toSource.Delta_best c - constrainedDeltaBestIntS M.toSource c ∅ ∧
      M.toSource.Delta_best c - constrainedDeltaBestIntS M.toSource c ∅ ≤
        C * (c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) *
          Real.exp (-((2 / 3 * Real.arsinh 1) * c + (π * Aopt / xiStar) * c ^ ((1 : ℝ) / 3))) := by
  obtain ⟨C, c₂, hC, hc₂, h⟩ := int_main_threshold_mixture M
  refine ⟨C, c₂, hC, hc₂, fun {c} hc => ?_⟩
  obtain ⟨-, h0, hle⟩ := h hc
  have hdiff : M.toSource.Delta_best c - constrainedDeltaBestIntS M.toSource c ∅ =
      M.toSource.T_V c - constrainedIntThresholdS M.toSource c ∅ := by
    unfold ShiftSource.Delta_best constrainedDeltaBestIntS; ring
  rw [hdiff]
  exact ⟨h0, hle⟩

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_main_gap_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_main_gap_mixture

/-! ### 4. `exp(-γ c^{1/3})` dominance and `int:main` first-cluster prefactor for integer optimisers -/

/-- The `int:main` upper-bound envelope `C c^{17/6} (log c)^{-2} exp(-L(ξ_*) c - Γ_* c^{1/3})`
is eventually `≤ exp(-γ c^{1/3})` for every `C > 0` and every `γ : ℝ` (shared across
`Integrality/IntMainSrc` and `FiveTerm/IntMainFiveTerm`). -/
theorem int_main_rate_eventually_le_exp_cbrt (C γ : ℝ) (hC : 0 < C) :
    ∀ᶠ c : ℝ in atTop,
      C * (c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) *
        Real.exp (-((2 / 3 * Real.arsinh 1) * c + (π * Aopt / xiStar) * c ^ ((1 : ℝ) / 3))) ≤
      Real.exp (-γ * c ^ ((1 : ℝ) / 3)) := by
  set L : ℝ := 2 / 3 * Real.arsinh 1 with hL
  have hLpos : 0 < L := by
    have : 0 < Real.arsinh 1 := Real.arsinh_pos_iff.mpr one_pos
    rw [hL]; positivity
  have hx : Tendsto (fun c : ℝ => c ^ ((1 : ℝ) / 3)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  have hpoly :=
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (17 / 2 : ℝ) 1 one_pos).comp hx).const_mul C
  have hsmall : ∀ᶠ c : ℝ in atTop, C * ((c ^ ((1 : ℝ) / 3)) ^ (17 / 2 : ℝ) *
      Real.exp (-1 * c ^ ((1 : ℝ) / 3))) < 1 :=
    hpoly.eventually (gt_mem_nhds (by simp))
  filter_upwards [hsmall, hx.eventually_ge_atTop (max 1 ((|γ| + 1) / L)),
    eventually_ge_atTop (Real.exp 1), eventually_ge_atTop (1 : ℝ)] with c hs hxc hce hc1
  have hc0 : 0 < c := by linarith
  set x : ℝ := c ^ ((1 : ℝ) / 3) with hxdef
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hxc
  have hxL : (|γ| + 1) / L ≤ x := (le_max_right _ _).trans hxc
  have hc3 : c = x ^ 3 := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have h176 : c ^ ((17 : ℝ) / 6) = x ^ (17 / 2 : ℝ) := by
    rw [hxdef, ← Real.rpow_mul hc0.le]; norm_num
  have hlog : 1 ≤ Real.log c := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hce
  have hG : 0 ≤ π * Aopt / xiStar * x := by
    have := Aopt_pos'; have := xiStar_pos; positivity
  have hpow : c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2 ≤ c ^ ((17 : ℝ) / 6) :=
    div_le_self (Real.rpow_nonneg hc0.le _) (by nlinarith only [hlog])
  have hLx : (γ + 1) * x ≤ L * c := by
    have h1 : |γ| + 1 ≤ L * x := by have := (div_le_iff₀ hLpos).mp hxL; linarith only [this]
    have h2 : γ + 1 ≤ |γ| + 1 := by linarith only [le_abs_self γ]
    rw [hc3]
    have hx0 : 0 ≤ x := by linarith
    have h3 : (|γ| + 1) * x ≤ (L * x) * x := mul_le_mul_of_nonneg_right h1 hx0
    have h4 : (L * x) * x * 1 ≤ (L * x) * x * x :=
      mul_le_mul_of_nonneg_left hx1 (by nlinarith only [h1, abs_nonneg γ, hx0])
    have h5 : (γ + 1) * x ≤ (|γ| + 1) * x := mul_le_mul_of_nonneg_right h2 hx0
    have h6 : L * x ^ 3 = (L * x) * x * x := by ring
    rw [h6]; nlinarith only [h3, h4, h5]
  have hexp1 : Real.exp (-((2 / 3 * Real.arsinh 1) * c + (π * Aopt / xiStar) * x)) ≤
      Real.exp (-γ * x) * Real.exp (-1 * x) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; rw [← hL]; nlinarith only [hLx, hG]
  have hE0 : 0 ≤ Real.exp (-γ * x) := (Real.exp_pos _).le
  calc C * (c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) *
        Real.exp (-((2 / 3 * Real.arsinh 1) * c + (π * Aopt / xiStar) * x))
      ≤ C * c ^ ((17 : ℝ) / 6) * (Real.exp (-γ * x) * Real.exp (-1 * x)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le) hexp1 (Real.exp_pos _).le (by positivity)
    _ = (C * (x ^ (17 / 2 : ℝ) * Real.exp (-1 * x))) * Real.exp (-γ * x) := by rw [h176]; ring
    _ ≤ 1 * Real.exp (-γ * x) := mul_le_mul_of_nonneg_right hs.le hE0
    _ = Real.exp (-γ * x) := one_mul _

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_main_rate_eventually_le_exp_cbrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_main_rate_eventually_le_exp_cbrt

/-- The `int:main` gap of a `CommonSource` is eventually `≤ exp(-γ c^{1/3})` for every `γ : ℝ`. -/
theorem int_main_gap_exp_small_src (S : CommonSource) (γ : ℝ) :
    ∀ᶠ c : ℝ in atTop,
      0 ≤ S.src.T_V c - constrainedIntThresholdS S.src c ∅ ∧
      S.src.T_V c - constrainedIntThresholdS S.src c ∅ ≤ Real.exp (-γ * c ^ ((1 : ℝ) / 3)) := by
  obtain ⟨C, c₂, hC, _, h⟩ := int_main_threshold_src S
  filter_upwards [eventually_ge_atTop c₂, int_main_rate_eventually_le_exp_cbrt C γ hC] with c hc hr
  exact ⟨(h hc).2.1, (h hc).2.2.trans hr⟩

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_main_gap_exp_small_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_main_gap_exp_small_src

/-- The `int:main` gap of a positive finite mixture `M` is eventually `≤ exp(-γ c^{1/3})` for every
`γ : ℝ`. -/
theorem int_main_gap_exp_small_mixture (M : MixtureData) (γ : ℝ) :
    ∀ᶠ c : ℝ in atTop,
      0 ≤ M.toSource.T_V c - constrainedIntThresholdS M.toSource c ∅ ∧
      M.toSource.T_V c - constrainedIntThresholdS M.toSource c ∅ ≤
        Real.exp (-γ * c ^ ((1 : ℝ) / 3)) := by
  obtain ⟨C, c₂, hC, _, h⟩ := int_main_threshold_mixture M
  filter_upwards [eventually_ge_atTop c₂, int_main_rate_eventually_le_exp_cbrt C γ hC] with c hc hr
  exact ⟨(h hc).2.1, (h hc).2.2.trans hr⟩

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_main_gap_exp_small_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_main_gap_exp_small_mixture

/-- **Theorem INT-3 (`int:main`), first-cluster raw-mass prefactor for integer optimisers of a
`CommonSource`** (`integrality.tex` line 500: "In particular the first-cluster prefactor is that of
`dsl:near-opt-mass`, with the actual terminal offset for mixtures and dominated sources"). -/
theorem int_optimiser_first_cluster_src (S : CommonSource) {r γ : ℝ}
    (hr_pos : 0 < r) (hr_sep : r < |airyZero 1 - airyZero 2|)
    (hγ : 2 * Real.pi * r / (3 * betaTip) < γ)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) (ν_seq : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure S.src (c n / 12),
      ν_seq n = meas.ν ∧ meas.ν (Ici (constrainedIntThresholdS S.src (c n) ∅))ᶜ = 0) :
    let amp : ℝ := 2 * Real.sqrt xiStar * (2 * xiStar) ^ (S.src.w - 1) * S.src.ampl xiStar /
      (Real.sqrt 3 * betaTip)
    Tendsto (fun n => (ν_seq n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal /
        (amp * airyNodeWeight 0 * (c n) ^ (-(1 / 6 : ℝ)) *
          Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n +
            (2 * Real.pi * |airyZero 1| / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
            (Real.pi / xiStar) * (S.src.T_V (c n) - TStar (c n)))))
      atTop (𝓝 1) := by
  refine sr_single_level_src_b_asym S hr_pos hr_sep hγ hc
    (η := fun n => S.src.T_V (c n) - constrainedIntThresholdS S.src (c n) ∅)
    (hc.eventually (int_main_gap_exp_small_src S γ)) ν_seq ?_
  filter_upwards [hν] with n ⟨meas, h1, h2⟩
  exact ⟨meas, h1, by simpa [sub_sub_cancel] using h2⟩

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_optimiser_first_cluster_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_optimiser_first_cluster_src

/-- **Theorem INT-3 (`int:main`), first-cluster raw-mass prefactor for integer optimisers of a
positive finite mixture `M : MixtureData`** (`integrality.tex` line 500, original parameter
`c = n`, un-rebased amplitude `M.toSource.ampl xiStar`, and actual terminal offset
`T_mix(c_n) - T_*(c_n)`). -/
theorem int_optimiser_first_cluster_mixture (M : MixtureData) {r γ : ℝ}
    (hr_pos : 0 < r) (hr_sep : r < |airyZero 1 - airyZero 2|)
    (hγ : 2 * Real.pi * r / (3 * betaTip) < γ)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) (ν_seq : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12),
      ν_seq n = meas.ν ∧ meas.ν (Ici (constrainedIntThresholdS M.toSource (c n) ∅))ᶜ = 0) :
    Tendsto (fun n => (ν_seq n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal /
        (2 * Real.sqrt xiStar * (2 * xiStar) ^ (M.w - 1) * M.toSource.ampl xiStar /
          (Real.sqrt 3 * betaTip) * airyNodeWeight 0 * (c n) ^ (-(1 / 6 : ℝ)) *
          Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n +
            (2 * Real.pi * |airyZero 1| / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
            (Real.pi / xiStar) * (M.toSource.T_V (c n) - TStar (c n)))))
      atTop (𝓝 1) := by
  refine sr_single_level_mixture_asym M hr_pos hr_sep hγ hc
    (η := fun n => M.toSource.T_V (c n) - constrainedIntThresholdS M.toSource (c n) ∅)
    (hc.eventually (int_main_gap_exp_small_mixture M γ)) ν_seq ?_
  filter_upwards [hν] with n ⟨meas, h1, h2⟩
  exact ⟨meas, h1, by simpa [sub_sub_cancel] using h2⟩

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_optimiser_first_cluster_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_optimiser_first_cluster_mixture

end FormalResearch.ModularBootstrap.Integrality
