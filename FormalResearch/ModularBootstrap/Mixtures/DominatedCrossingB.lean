module

public import FormalResearch.ModularBootstrap.Mixtures.DominatedWeight
public import FormalResearch.ModularBootstrap.Mixtures.DominatedFloorSufficiency
public import FormalResearch.ModularBootstrap.Mixtures.RampedSource

/-!
# `pmix:crossing` (b), `K7`, and `SmoothWeight` for General Dominated Sources `(H_{w, λ})`
(`positive_mixtures.tex`, Lemma PM.3 (b) `pmix:comb-vac`, Lemma PM.6 `pmix:smooth`,
Corollary PM.7 `pmix:o1`)

`Mixtures/CrossingB.lean` (`pmix_crossing_b_meas`, `comb_term_le`) is stated for a measure `ShiftSource`; the
statements here are its transcriptions for `D : DominatedSource` (through `D.toShiftSource`), and the `K7` and
`SmoothWeight` results below are for arbitrary compactly supported finite real signed Borel measures `λ`
on `[0, S]` (`D : DominatedSource` and `DominatedFloor.IsLaplacePositive`):

* `DominatedSource.testClass_of_trivial`: any test function of the trivial product `(w, Q ≡ 1)` at
  charge `D.a` belongs to `D.TestClass`.
* **`DominatedSource.pmix_crossing_b_dom`** (`positive_mixtures.tex:179–184`, Lemma PM.3 (b) /
  `pmix:comb-vac`): comb membership `D.TestClass (pairOdd h ĥ)`, decay, and the signed-measure
  comb vacuum identity
  `g_vac = ½ ∫_{[0, S]} H₀(b_{a - r}) dλ(r) - π ∫₀^∞ h₀(t) V(t) dt`.
* **`DominatedSource.comb_term_le_dom`**: `‖½ ∫_{[0, S]} H₀(b_{a - r}) dλ(r)‖ ≤ ‖λ‖_TV = C_vac`
  whenever `‖H₀(b_{a - r})‖ ≤ 2` on `[0, S]`.
* **`DominatedSource.k7_dom`**: `K7` comb membership, vacuum identity, and comb-term bound for any
  `D : DominatedSource` and `InnerCombHyp D.cTilde B` with source-free `K7ConclusionW` at `(w, 1)`.
* **`DominatedFloor.exists_smoothWeight_of_laplacePositive`** and
  **`DominatedSource.exists_smoothWeight_dom`**: via Step 1 (`pmix_weight_b_dom`) and Step 3
  (`exists_dominatedSource_family_of_criterion`, PM-S0), every compactly supported signed Borel
  measure with `IsLaplacePositive` (and in particular every `D : DominatedSource`) yields a
  `Mixtures.SmoothWeight w hw` with `W.V c' t = lamCardyV w lam (c'/12) t` and `W.A = lamAmp lam`,
  making `pmix_smooth_vacbound` and `pmix_smooth` (`Mixtures/SmoothVacuum.lean`, Lemma PM.6)
  applicable immediately without atomicity.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real FourierTransform ENNReal

namespace FormalResearch.ModularBootstrap.Duality.DominatedSource

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.ModularBootstrap.FiveTerm.CtuWeightMeasure
open FormalResearch.ModularBootstrap.FiveTerm.CtuWeightComplexMeasure
open FormalResearch.ModularBootstrap.Upper.Membership
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Hankel
open FormalResearch.ModularBootstrap.Upper.Window.Cardy
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.Mixtures.DominatedFloor

variable (D : DominatedSource)

/-- **`pmix:crossing` (b) for a general dominated source** (`positive_mixtures.tex:179–184`,
Lemma PM.3 (b), `pmix:comb-vac`): for `(h, ĥ, H0)` satisfying the hypotheses of `fwM_of_decay` at
parameter `c' = D.cTilde = 12 D.a`, `g_w = ½ (h - ĥ)` belongs to `D.TestClass`, obeys
`DecayBound D.cTilde C (pairOdd h ĥ)`, and satisfies the signed-measure comb vacuum identity
`g_vac = ½ ∫_{[0, S]} H₀(b_{a - r}) dλ(r) - π ∫₀^∞ h(t) V(t) dt`. -/
theorem pmix_crossing_b_dom {C : ℝ} {h ĥ : ℝ → ℝ} {H0 : ℂ → ℂ}
    (hcont : ContinuousOn h (Ici 0)) (hcont' : ContinuousOn ĥ (Ici 0))
    (hd : DecayBound D.cTilde C h) (hd' : DecayBound D.cTilde C ĥ)
    (hF : 𝓕 (radialLift D.w h) = radialLift D.w ĥ)
    (hH : StripContinuation D.cTilde h H0) :
    D.TestClass (pairOdd h ĥ) ∧ DecayBound D.cTilde C (pairOdd h ĥ) ∧
      ((D.gVac (pairOdd h ĥ) : ℝ) : ℂ) =
        (1 / 2 : ℂ) * sIntC D.posPart D.negPart (fun r => H0 (bAlpha D.cTilde (D.a - r))) -
          (π : ℂ) * ((∫ t in Ioi (0 : ℝ), h t * D.cardyV t : ℝ) : ℂ) := by
  have hc' : 0 < D.cTilde := D.cTilde_pos
  have hshift : D.toShiftSource.ShiftLE (D.cTilde / 12) := by
    rw [D.cTilde_div_12]; exact D.toShiftSource_shiftLE
  obtain ⟨hmem, hdec, hvac⟩ := Mixtures.pmix_crossing_b_meas D.toShiftSource hc' hshift
    (fun {g} hg => by
      rw [D.cTilde_div_12] at hg ⊢
      exact (D.testClass_toShiftSource_iff g).1 (D.testClass_of_trivial hg).1)
    hcont hcont' hd hd' hF hH
  rw [D.cTilde_div_12] at hmem hvac
  exact ⟨(D.testClass_toShiftSource_iff _).2 hmem, hdec, hvac⟩

/-- **Comb-term bound of `pmix:comb-vac` for general dominated sources**:
`‖½ ∫_{[0, S]} H₀(b_{a - r}) dλ(r)‖ ≤ ‖λ‖_TV` whenever `‖H₀(b_{a - r})‖ ≤ 2` on `[0, S]`. -/
theorem comb_term_le_dom {H0 : ℂ → ℂ}
    (hb : ∀ r ∈ Icc 0 D.S, ‖H0 (bAlpha D.cTilde (D.a - r))‖ ≤ 2) :
    ‖(1 / 2 : ℂ) * sIntC D.posPart D.negPart (fun r => H0 (bAlpha D.cTilde (D.a - r)))‖ ≤ D.tv := by
  have h := Mixtures.comb_term_le (src := D.toShiftSource) (c' := D.cTilde) (H0 := H0)
    (fun r hr => by rw [D.cTilde_div_12]; exact hb r hr)
  rw [D.cTilde_div_12, D.toShiftSource_tv] at h
  exact h

/-- **`K7` / `pmix:crossing` (b) for an inner comb on a general dominated source**:
at `c' = D.cTilde`, for an inner comb `B` (`InnerCombHyp D.cTilde B`) satisfying the source-free
weight-`w` `K7` conclusion at `(w, 1)`, `g_w = ½ (h₀ - ĥ₀)` belongs to `D.TestClass`, satisfies
the signed-measure vacuum identity `pmix:comb-vac`, and its comb term is bounded by `D.tv`. -/
theorem k7_dom {B : ℂ → ℂ} (hB : InnerCombHyp D.cTilde B)
    (hK : K7ConclusionW (trivialProductProblem D.w D.hw) D.cTilde B) :
    D.TestClass
        (pairOdd (combProfile D.cTilde B) (hankelTransform D.w (combProfile D.cTilde B))) ∧
      ((D.gVac
          (pairOdd (combProfile D.cTilde B)
            (hankelTransform D.w (combProfile D.cTilde B))) : ℝ) : ℂ) =
        (1 / 2 : ℂ) * sIntC D.posPart D.negPart
            (fun r => combH0 B (bAlpha D.cTilde (D.a - r))) -
          (π : ℂ) * ((∫ t in Ioi (0 : ℝ), combProfile D.cTilde B t * D.cardyV t : ℝ) : ℂ) ∧
      ‖(1 / 2 : ℂ) * sIntC D.posPart D.negPart
          (fun r => combH0 B (bAlpha D.cTilde (D.a - r)))‖ ≤ D.tv := by
  have hc' : 0 < D.cTilde := D.cTilde_pos
  obtain ⟨C, _, hd, hd', -, -, -⟩ := hK
  have hF : 𝓕 (radialLift D.w (combProfile D.cTilde B)) =
      radialLift D.w (hankelTransform D.w (combProfile D.cTilde B)) :=
    fourier_radialLift_eq_hankelTransform D.hw _
  have hcont' : ContinuousOn (hankelTransform D.w (combProfile D.cTilde B)) (Ici 0) :=
    continuousOn_hankelTransform D.hw (hB.integrable_liftW D.hw hc' hd)
  have hcont : ContinuousOn (combProfile D.cTilde B) (Ici 0) := hB.continuousOn_combProfile hc'
  obtain ⟨hmem, -, hvac⟩ := D.pmix_crossing_b_dom hcont hcont' hd hd' hF (hB.stripContinuation hc')
  refine ⟨hmem, hvac, D.comb_term_le_dom (fun r hr => ?_)⟩
  set α : ℝ := D.a - r
  have hα1 : α ≤ D.cTilde / 12 := by rw [D.cTilde_div_12]; linarith only [hr.1]
  have hbim : |(bAlpha D.cTilde α).im| ≤ 1 / 2 := bAlpha_mem_closedStrip hc' hα1
  have hy0 : 0 ≤ Real.sqrt (3 * α / D.cTilde) := Real.sqrt_nonneg _
  have hy1 : Real.sqrt (3 * α / D.cTilde) ≤ 1 / 2 := by
    simpa [bAlpha, abs_of_nonneg hy0] using hbim
  unfold combH0
  rw [norm_mul]
  have e1 : bAlpha D.cTilde α = Complex.I * ((Real.sqrt (3 * α / D.cTilde) : ℝ) : ℂ) := rfl
  calc ‖sechSqProfile (bAlpha D.cTilde α)‖ * ‖B (bAlpha D.cTilde α)‖ ≤ 2 * 1 := by
        rw [e1]
        exact mul_le_mul (norm_sechSqProfile_imag_le hy0 hy1)
          (hB.bound _ (by rw [← e1]; exact hbim)) (norm_nonneg _) (by norm_num)
    _ = 2 := by norm_num

end FormalResearch.ModularBootstrap.Duality.DominatedSource

/-! ### 3. `SmoothWeight` for general signed Borel measures (`pmix:smooth` input) -/

namespace FormalResearch.ModularBootstrap.Mixtures.DominatedFloor

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Duality
open FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.Upper.Window
open FormalResearch.ModularBootstrap.Upper.Window.Cardy
open FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.Special

/-- **Every compactly supported finite signed Borel measure satisfying `IsLaplacePositive` gives a
`SmoothWeight`** (hypotheses (i)–(ii) of `pmix:smooth` for `V_{c'}(t) = lamCardyV w lam (c'/12) t`
and `A = lamAmp lam`), combining Step 1 (`pmix_weight_b_dom`) with Step 3
(`exists_dominatedSource_family_of_criterion`). -/
theorem exists_smoothWeight_of_laplacePositive (w : ℕ) (hw : 1 ≤ w) {S : ℝ} (hS : 0 ≤ S)
    (lam : SignedMeasure ℝ) (hsupp : lam.totalVariation (Icc 0 S)ᶜ = 0)
    (hlp : IsLaplacePositive lam) :
    ∃ W : SmoothWeight w hw,
      (∀ c' t : ℝ, W.V c' t = lamCardyV w lam (c' / 12) t) ∧
      (∀ x : ℝ, W.A x = lamAmp lam x) := by
  have hξ : 0 < xiStar := xiStar_pos
  obtain ⟨Q₀, d, a₀, _, _, ha₀_gt, hfam⟩ :=
    exists_dominatedSource_family_of_criterion w hw hS lam hsupp hlp
  obtain ⟨D₀, hD₀w, hD₀S, hD₀lam, _, _, _⟩ := hfam (le_refl a₀)
  obtain ⟨⟨Cx, n₀, hCx, hreal⟩, -, -, -, -⟩ :=
    D₀.pmix_weight_b_dom (x₀ := xiStar / 2) (half_pos hξ)
  obtain ⟨CF, cF, hCF, hFb⟩ := cardyFarBoundP_prob (trivialProductProblem w hw)
    (x₀ := xiStar + 1 / 2) (by linarith only [hξ])
  have hD₀_V : ∀ a' t : ℝ, D₀.cardyVAt a' t = lamCardyV w lam a' t := fun a' t => by
    unfold DominatedSource.cardyVAt lamCardyV DominatedSource.posPart DominatedSource.negPart
      lamPos lamNeg
    rw [hD₀w, hD₀lam]
  have hD₀_A : ∀ x : ℝ, D₀.ampl x = lamAmp lam x := fun x => by
    unfold DominatedSource.ampl lamAmp DominatedSource.posPart DominatedSource.negPart
      lamPos lamNeg
    rw [hD₀lam]
  have hD₀_tv : D₀.tv = lamTv lam := by
    unfold DominatedSource.tv lamTv
    rw [hD₀lam]
  have htv_pos : 0 < lamTv lam := hD₀_tv ▸ D₀.tv_pos
  let c_cut : ℝ := max (max 1 (max (12 * a₀) n₀)) cF
  have hD_at : ∀ {c' : ℝ}, c_cut ≤ c' →
      ∃ Dc : DominatedSource,
        Dc.w = w ∧ Dc.a = c' / 12 ∧ Dc.tv = lamTv lam ∧
        (∀ t : ℝ, Dc.cardyV t = lamCardyV w lam (c' / 12) t) := by
    intro c' hc'
    have h12 : 12 * a₀ ≤ c' :=
      (le_max_left _ _).trans ((le_max_right 1 _).trans ((le_max_left _ _).trans hc'))
    obtain ⟨Dc, hDcw, _, hDclam, _, _, hDca⟩ := hfam (a := c' / 12) (by linarith only [h12])
    refine ⟨Dc, hDcw, hDca, ?_, fun t => ?_⟩
    · unfold DominatedSource.tv lamTv; rw [hDclam]
    · unfold DominatedSource.cardyV DominatedSource.signedInt lamCardyV
        FiveTerm.CtuWeightMeasure.cardyVS FiveTerm.CtuWeightMeasure.sInt
        DominatedSource.posPart DominatedSource.negPart lamPos lamNeg
      rw [hDcw, hDca, hDclam]
  refine ⟨{
    V := fun c' t => lamCardyV w lam (c' / 12) t
    A := lamAmp lam
    c₀ := c_cut
    K := Cx
    hK := hCx
    L := 4 * π * S * lamTv lam
    hL := by positivity [Real.pi_pos, hS, htv_pos.le]
    Cd := lamTv lam
    hCd := htv_pos.le
    nonneg := fun {c' t} hc ht => by
      obtain ⟨Dc, _, _, _, hV⟩ := hD_at hc
      rw [← hV t]
      exact Dc.cardyV_nonneg ht
    cont := fun {c'} hc => by
      obtain ⟨Dc, _, _, _, hV⟩ := hD_at hc
      have heq : lamCardyV w lam (c' / 12) = Dc.cardyV := funext fun t => (hV t).symm
      rw [heq]
      exact Dc.continuous_cardyV
    dom := fun {c' t} hc ht => by
      obtain ⟨Dc, hDcw, hDca, hDctv, hV⟩ := hD_at hc
      rw [← hV t, ← hDctv, ← hDcw, ← hDca]
      exact Dc.cardyV_le ht
    asymp := fun {c' x} hc hx => by
      have hn₀ : n₀ ≤ c' :=
        (le_max_right _ _).trans ((le_max_right 1 _).trans ((le_max_left _ _).trans hc))
      have hstep := hreal hn₀ hx.1
      rwa [hD₀_V (c' / 12) (c' * x ^ 2 / 3), hD₀_A x, hD₀w] at hstep
    A_pos := hlp.2 xiStar hξ
    A_nonneg := fun x hx => (hlp.2 x (by linarith only [hx.1, hξ])).le
    A_lip := fun x hx => by
      have hlip := D₀.abs_ampl_sub_le (x := x) (y := xiStar)
        (by linarith only [hx.1, hξ]) hξ.le
      rwa [hD₀_A x, hD₀_A xiStar, hD₀S, hD₀_tv] at hlip
    far := ⟨lamTv lam * CF, c_cut, mul_pos htv_pos hCF, fun c' hc x hx => by
      obtain ⟨Dc, hDcw, hDca, hDctv, hV⟩ := hD_at hc
      obtain ⟨_, hvb⟩ := hFb c' ((le_max_right _ _).trans hc) x hx
      have ht_nn : 0 ≤ c' * x ^ 2 / 3 := by
        have hc1 : 1 ≤ c' := (le_max_left 1 _).trans ((le_max_left _ _).trans hc)
        positivity
      have hVn : 0 ≤ lamCardyV w lam (c' / 12) (c' * x ^ 2 / 3) := by
        rw [← hV _]; exact Dc.cardyV_nonneg ht_nn
      refine ⟨hVn, ?_⟩
      have hup : lamCardyV w lam (c' / 12) (c' * x ^ 2 / 3) ≤
          lamTv lam * kernelK w (c' / 12) (c' * x ^ 2 / 3) := by
        rw [← hV _, ← hDctv, ← hDcw, ← hDca]; exact Dc.cardyV_le ht_nn
      have hE : 0 ≤ Real.exp (-(c' * Bessel.besselL x)) * (2 / 3 * c' * x) := by
        have hc1 : 1 ≤ c' := (le_max_left 1 _).trans ((le_max_left _ _).trans hc)
        have hx0 : 0 ≤ x := by linarith only [hx, hξ]
        positivity
      have hKt : kernelK w (c' / 12) (c' * x ^ 2 / 3) =
          (trivialProductProblem w hw).cardyV (c' / 12) (c' * x ^ 2 / 3) := by
        rw [trivial_cardyV]
      calc lamCardyV w lam (c' / 12) (c' * x ^ 2 / 3) *
            Real.exp (-(c' * Bessel.besselL x)) * (2 / 3 * c' * x)
          = lamCardyV w lam (c' / 12) (c' * x ^ 2 / 3) *
              (Real.exp (-(c' * Bessel.besselL x)) * (2 / 3 * c' * x)) := by ring
        _ ≤ (lamTv lam * kernelK w (c' / 12) (c' * x ^ 2 / 3)) *
              (Real.exp (-(c' * Bessel.besselL x)) * (2 / 3 * c' * x)) :=
            mul_le_mul_of_nonneg_right hup hE
        _ = lamTv lam * ((trivialProductProblem w hw).cardyV (c' / 12) (c' * x ^ 2 / 3) *
              Real.exp (-(c' * Bessel.besselL x)) * (2 / 3 * c' * x)) := by rw [hKt]; ring
        _ ≤ lamTv lam * (CF * √c' * √x * (1 + x) ^ (w - 1)) :=
            mul_le_mul_of_nonneg_left hvb htv_pos.le
        _ = _ := by ring⟩
  }, fun _ _ => rfl, fun _ => rfl⟩

end FormalResearch.ModularBootstrap.Mixtures.DominatedFloor

namespace FormalResearch.ModularBootstrap.Duality.DominatedSource

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.FiveTerm.CtuWeightComplexMeasure
open FormalResearch.ModularBootstrap.Upper.Membership
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Hankel
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.Mixtures.DominatedFloor

/-- **Every `D : DominatedSource` produces a `SmoothWeight`** across large charges via PM-S0
necessity (`D.pmix_floor_necessity_dom`) and `exists_smoothWeight_of_laplacePositive`:
`W.V c' t = D.cardyVAt (c' / 12) t` and `W.A x = D.ampl x`. -/
theorem exists_smoothWeight_dom (D : DominatedSource) :
    ∃ W : SmoothWeight D.w D.hw,
      (∀ c' t : ℝ, W.V c' t = D.cardyVAt (c' / 12) t) ∧
      (∀ x : ℝ, W.A x = D.ampl x) :=
  exists_smoothWeight_of_laplacePositive D.w D.hw D.hS D.lam D.hsupp D.pmix_floor_necessity_dom

end FormalResearch.ModularBootstrap.Duality.DominatedSource

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.pmix_crossing_b_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.pmix_crossing_b_dom

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.comb_term_le_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.comb_term_le_dom

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.k7_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.k7_dom

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.DominatedFloor.exists_smoothWeight_of_laplacePositive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.DominatedFloor.exists_smoothWeight_of_laplacePositive

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.exists_smoothWeight_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.exists_smoothWeight_dom
