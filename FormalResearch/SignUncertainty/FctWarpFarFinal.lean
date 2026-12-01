/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFarCore
public import FormalResearch.SignUncertainty.FctWarpFarConst
public import FormalResearch.SignUncertainty.FctWarpMacFarStmt
public import FormalResearch.SignUncertainty.FctWarpSplitErrors
public import FormalResearch.SignUncertainty.FctWarpFarReduce
public import FormalResearch.SignUncertainty.FctWarpFarCore
public import FormalResearch.SignUncertainty.FctWarpZeroKSize
public import FormalResearch.SignUncertainty.FctKernelBandStar
public import FormalResearch.SignUncertainty.FctKernelCEBand

/-!
# Far band `fct:warp-asymp` (4): `FctWarpFarStmt`

`fctWarpFar_proved`: for every `K₄ ≥ 1` and `h : FctWarpSolveStmt K₄`, the far-band lower bound
`c⁻¹ n F - C c^{-2} L^{-2} ≤ h_warp/N_c` for `L ≥ ¼ log c` (`n = 1/N_c`, `F = physF`).

The main term is exact: `(1/N_c)(|C_Ai| c^{-5/6}/(L - L₁)) (c^{1/3}/π) (π²/12) √(π/(c u)) = c⁻¹ n F`,
`u = L - θ₁^ε/c`, by `uctIfl u = α_fl u^{-3/2}` and `|C_Ai| π^{3/2}/12 = α_fl` (`farConst`).

Class: proved (the far band of `fct:warp-asymp` (4), lower-bound form; the paper's `+ O(c^{-2} L^{-2})` is the error
here and the upper half is not needed).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-- The exact main term of the far band. -/
lemma farMain_eq {c u L L1 n : ℝ} (hc : 0 < c) (hu : 0 < u) :
    n * (|uctCAi| * c ^ (-(5 / 6 : ℝ)) / (L - L1)) *
        ((c ^ (1 / 3 : ℝ) / π) * ((π ^ 2 / 12) * Real.sqrt (π / (c * u)))) =
      c⁻¹ * n * ((u / (L - L1)) * uctIfl u) := by
  have hpi := Real.pi_pos
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.mpr hpi
  have hsq : Real.sqrt (π / (c * u)) = Real.sqrt π * c ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_div hpi.le, Real.sqrt_mul hc.le, Real.sqrt_eq_rpow c, Real.sqrt_eq_rpow u,
      Real.rpow_neg hc.le, Real.rpow_neg hu.le]
    field_simp
  have hcc : c ^ (-(5 / 6 : ℝ)) * c ^ (1 / 3 : ℝ) * c ^ (-(1 / 2 : ℝ)) = c⁻¹ := by
    rw [← Real.rpow_add hc, ← Real.rpow_add hc, ← Real.rpow_neg_one]; norm_num
  have huu : u * u ^ (-(3 / 2 : ℝ)) = u ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_one_add' hu.le (by norm_num)]; norm_num
  have hF := farConst
  unfold uctIfl
  rw [hsq, ← hF]
  rw [show u / (L - L1) * (|uctCAi| * (π * Real.sqrt π) / 12 * u ^ (-(3 / 2 : ℝ))) =
      |uctCAi| * (π * Real.sqrt π) / 12 * ((u * u ^ (-(3 / 2 : ℝ))) / (L - L1)) by ring, huu]
  rw [← hcc]
  ring_nf
  field_simp


set_option maxHeartbeats 800000 in
/-- **`fct:warp-asymp` (4), lower-bound form (far band): `FctWarpFarStmt h` is proved.** -/
theorem fctWarpFar_proved {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmt K4) : FctWarpFarStmt h := by
  obtain ⟨C, c₁, hC0, hc164, hcore⟩ := farCore hK4 h
  obtain ⟨c₂, hc₂8, hred⟩ := warpMainNoRight_eq_phaseIntegral hK4 h
  obtain ⟨c₃, hc₃1, hNc⟩ := fctNcC_eq_fctNc hK4 h
  obtain ⟨Cz, cz, hz⟩ := fctWarpZero_of_solve h
  obtain ⟨KL, cL, -, hL1b⟩ := FctSym.physL1_le (fctWarpT1 h) ⟨Cz, cz, fun ε c hε hc => (hz ε c hε hc).1⟩
  obtain ⟨Kθ, hKθ⟩ := FctSym.ctTheta1_bound
  have ev : ∀ {p η : ℝ}, 0 < p → 0 < η → ∀ᶠ c : ℝ in atTop, c ^ (-p) ≤ η := fun {p η} hp hη => by
    obtain ⟨c₀, -, hc₀⟩ := FctSym.exists_rpow_neg_le hp hη
    exact eventually_atTop.mpr ⟨c₀, hc₀⟩
  have hev : ∀ᶠ c : ℝ in atTop, (c₁ ≤ c ∧ c₂ ≤ c ∧ c₃ ≤ c ∧ cL ≤ c ∧ Real.exp 16 ≤ c ∧ |Kθ| + 1 ≤ c) ∧
      c ^ (-(2 / 3 : ℝ)) ≤ 1 / (|KL| + 1) := by
    refine ((((eventually_ge_atTop c₁).and (eventually_ge_atTop c₂)).and
      ((eventually_ge_atTop c₃).and (eventually_ge_atTop cL))).and
      ((eventually_ge_atTop (Real.exp 16)).and (eventually_ge_atTop (|Kθ| + 1)))).and
      (ev (p := 2 / 3) (η := 1 / (|KL| + 1)) (by norm_num) (by positivity)) |>.mono ?_
    rintro c ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩, h7⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩
  obtain ⟨c₀, hc₀⟩ := eventually_atTop.mp hev
  refine ⟨4 * |uctCAi| * C / π, max c₀ 2, by positivity, le_max_right _ _, ?_⟩
  intro ε c ξ hε hc hξ hL
  have hc' : c₀ ≤ c := (le_max_left _ _).trans hc
  obtain ⟨⟨F1, F2, F3, F4, F5, F6⟩, F7⟩ := hc₀ c hc'
  have hc0 : 0 < c := by linarith only [F1, hc164]
  have hc1 : 1 ≤ c := by linarith only [F1, hc164]
  set L := Real.log (π ^ 2 * ξ) with hLdef
  have hL4 : 4 ≤ L := by
    have : (16 : ℝ) ≤ Real.log c := by
      calc (16 : ℝ) = Real.log (Real.exp 16) := (Real.log_exp 16).symm
        _ ≤ Real.log c := Real.log_le_log (Real.exp_pos _) F5
    linarith only [hL, this]
  have hL0 : 0 < L := by linarith only [hL4]
  set L1 := fctWarpL1 h ε c with hL1def
  have hL1eq : L1 = physL1 (fctWarpT1 h) ε c := by
    unfold physL1 fctWarpT1
    rw [show π ^ 2 * (c / π ^ 2 * Real.exp (fctWarpL1 h ε c)) / c = Real.exp (fctWarpL1 h ε c) by
      field_simp, Real.log_exp]
  have hL1_1 : |L1| ≤ 1 := by
    have h1 := hL1b ε c hε F4
    rw [← hL1eq] at h1
    refine h1.trans ?_
    calc KL * c ^ (-(2 / 3 : ℝ)) ≤ |KL| * (1 / (|KL| + 1)) :=
          mul_le_mul (le_abs_self _) F7 (Real.rpow_nonneg hc0.le _) (abs_nonneg _)
      _ ≤ 1 := by rw [← div_eq_mul_one_div, div_le_one (by positivity)]; linarith only [(by norm_num : (0 : ℝ) < 1)]
  have hLL1 : L / 2 ≤ L - L1 := by linarith only [(abs_le.mp hL1_1).2, hL4]
  have hLL1pos : 0 < L - L1 := by linarith only [hLL1, hL0]
  have hθ : |ctTheta1 ε / c| ≤ 1 := by
    rw [abs_div, abs_of_pos hc0, div_le_one hc0]
    exact (hKθ ε).trans (le_abs_self _) |>.trans (by linarith only [F6])
  have hu : L - physShift ε c = L - ctTheta1 ε / c := rfl
  set u : ℝ := L - ctTheta1 ε / c with hudef
  have hu0 : 0 < u := by linarith only [(abs_le.mp hθ).2, hL4]
  -- the normalisation
  obtain ⟨-, hNc1, hNc2, -⟩ := hNc ε c hε (by linarith only [F3, hc₃1])
  have hNcpos : 0 < fctNc h ε c := by linarith only [hNc1]
  set n : ℝ := 1 / fctNc h ε c with hn
  have hn0 : 0 < n := by positivity
  have hn2 : n ≤ 2 := by
    rw [hn, div_le_iff₀ hNcpos]; linarith only [hNc1]
  -- the identity of the reduction and the core estimate
  have hne : Real.log (π ^ 2 * ξ) ≠ fctWarpL1 h ε c := by
    intro hh; linarith only [hh, hLL1, hL0, hLdef]
  have hmain := hred ε c ξ hε (by linarith only [F2, hc₂8]) hξ hne
  have hRe := hcore (ε := ε) (c := c) (L := L) hε F1 hL
  set R := (warpPhaseIntegral K4 ε c L1 (fctWarpAlpha h ε c) L).re with hR
  rw [hmain]
  set p : ℝ := c ^ (1 / 3 : ℝ) / π with hp
  have hp0 : 0 < p := by positivity
  set q : ℝ := |uctCAi| * c ^ (-(5 / 6 : ℝ)) / (L - L1) with hq
  have hq0 : 0 ≤ q := by positivity
  have hX := farMain_eq (c := c) (u := u) (L := L) (L1 := L1) (n := n) hc0 hu0
  rw [← hq, ← hp] at hX
  have hphysF : physF (physShift ε c) (physL1 (fctWarpT1 h) ε c) L = (u / (L - L1)) * uctIfl u := by
    unfold physF physShift; rw [← hL1eq]
  rw [hphysF]
  rw [← hX]
  set X : ℝ := (π ^ 2 / 12) * Real.sqrt (π / (c * u)) with hXdef
  set E : ℝ := C * (c ^ (-(3 / 2 : ℝ)) * L⁻¹) with hE
  have hE0 : 0 ≤ E := by positivity
  have hRe' : X - E ≤ R := hRe
  have h1 : n * q * (p * (X - E)) ≤ n * q * (p * R) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRe' hp0.le) (by positivity)
  have hbd : n * q * (p * E) ≤ (4 * |uctCAi| * C / π) * (c ^ 2)⁻¹ * (L ^ 2)⁻¹ := by
    have hq' : q ≤ |uctCAi| * c ^ (-(5 / 6 : ℝ)) * (2 * L⁻¹) := by
      rw [hq, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [inv_le_comm₀ hLL1pos (by positivity), mul_inv, inv_inv]
      linarith only [hLL1]
    have hcc : c ^ (-(5 / 6 : ℝ)) * c ^ (1 / 3 : ℝ) * c ^ (-(3 / 2 : ℝ)) = (c ^ 2)⁻¹ := by
      have e : (-(5 / 6 : ℝ)) + 1 / 3 + -(3 / 2) = -(2 : ℝ) := by norm_num
      rw [← Real.rpow_add hc0, ← Real.rpow_add hc0, e, Real.rpow_neg hc0.le, Real.rpow_two]
    calc n * q * (p * E) ≤ 2 * (|uctCAi| * c ^ (-(5 / 6 : ℝ)) * (2 * L⁻¹)) * (p * E) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hn2 hq' hq0 (by norm_num)) (by positivity)
      _ = (4 * |uctCAi| * C / π) * (c ^ (-(5 / 6 : ℝ)) * c ^ (1 / 3 : ℝ) * c ^ (-(3 / 2 : ℝ))) * (L⁻¹ * L⁻¹) := by
          rw [hp, hE]; ring
      _ = (4 * |uctCAi| * C / π) * (c ^ 2)⁻¹ * (L ^ 2)⁻¹ := by rw [hcc]; ring
  have hexp : n * q * (p * (X - E)) = n * q * (p * X) - n * q * (p * E) := by ring
  linarith only [h1, hbd, hexp]


/-! ### The kind-indexed far headline (named splitting inputs)

The splitting-layer facts used by the far headline are stated as kind-indexed `Prop`s (`FctNcBoundsStmtK`, `FctWarpMainStmtK`),
proved at `.star` from the star lemmas, so the star headline stays unconditional. `fctWarpFar_providedK` takes them as hypotheses. -/

open FormalResearch.SignUncertainty.FctCompD

/-- The kind-indexed real normalisation `N_c` of the zero pair (star: `fctNc h`). -/
noncomputable def fctNcK (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) : ℝ → ℝ → ℝ :=
  fctNcRealK kind K4 (fctWarpL1K kind h) (fctWarpAlphaK kind h)

/-- The kind-indexed normalised density (star: `warpMainNoRightDensity h`). -/
noncomputable def warpMainNoRightDensityK (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4)
    (ε c ξ : ℝ) : ℝ :=
  (uctCAi * c ^ (-(1 / 2 : ℝ)) / (2 * π)) *
    (∫ τ : ℝ, mellinK0 c ((τ : ℂ) * Complex.I) ξ *
      ((c : ℂ) * fctPsiK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c) ((τ : ℂ) * Complex.I) /
        (fctNcK kind h ε c : ℂ))).re

/-- **Named input (normalisation).** For `c` large, `1/2 ≤ N_c ≤ 3/2` for the kind `kind` (star: `fctNcC_eq_fctNc`). -/
def FctNcBoundsStmtK (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) : Prop :=
  ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ ε c : ℝ, kindEps kind ε → c₀ ≤ c → 1 / 2 ≤ fctNcK kind h ε c ∧ fctNcK kind h ε c ≤ 3 / 2

/-- **Named input (reduction).** The normalised density is the phase integral (star: `warpMainNoRight_eq_phaseIntegral`). -/
def FctWarpMainStmtK (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) : Prop :=
  ∃ c₀ : ℝ, 8 ≤ c₀ ∧ ∀ ε c ξ : ℝ, kindEps kind ε → c₀ ≤ c → 0 < ξ →
    Real.log (π ^ 2 * ξ) ≠ fctWarpL1K kind h ε c →
      warpMainNoRightDensityK kind h ε c ξ =
        (1 / fctNcK kind h ε c) * (|uctCAi| * c ^ (-(5 / 6 : ℝ)) / (Real.log (π ^ 2 * ξ) - fctWarpL1K kind h ε c)) *
          ((c ^ (1 / 3 : ℝ) / π) *
            (warpPhaseIntegralK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c)
              (Real.log (π ^ 2 * ξ))).re)

/-- The star case of the normalisation input, from `fctNcC_eq_fctNc`. -/
lemma fctNcBoundsK_star {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmt K4) : FctNcBoundsStmtK .star h := by
  obtain ⟨c₃, hc₃1, hNc⟩ := fctNcC_eq_fctNc hK4 h
  refine ⟨c₃, hc₃1, fun ε c hε hc => ?_⟩
  obtain ⟨-, h1, h2, -⟩ := hNc ε c hε hc
  exact ⟨h1, h2⟩

/-- The star case of the reduction input, from `warpMainNoRight_eq_phaseIntegral`. -/
lemma warpMainK_star {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmt K4) : FctWarpMainStmtK .star h := by
  obtain ⟨c₂, hc₂8, hred⟩ := warpMainNoRight_eq_phaseIntegral hK4 h
  exact ⟨c₂, hc₂8, fun ε c ξ hε hc hξ hne => hred ε c ξ hε hc hξ hne⟩

/-- The kind-indexed far-band statement (star: `FctWarpFarStmt`). -/
def FctWarpFarStmtK (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) : Prop :=
  ∃ C c₀ : ℝ, 0 ≤ C ∧ 2 ≤ c₀ ∧ ∀ {ε c ξ : ℝ}, kindEps kind ε → c₀ ≤ c → 0 < ξ →
    1 / 4 * Real.log c ≤ Real.log (π ^ 2 * ξ) →
    c⁻¹ * (1 / fctNcK kind h ε c) * physF (physShift ε c) (physL1 (fctWarpT1K kind h) ε c) (Real.log (π ^ 2 * ξ)) -
        C * (c ^ 2)⁻¹ * ((Real.log (π ^ 2 * ξ)) ^ 2)⁻¹ ≤
      warpMainNoRightDensityK kind h ε c ξ

/-- The kind-indexed macroscopic-band statement (star: `FctWarpMacStmt`). -/
def FctWarpMacStmtK (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) : Prop :=
  ∃ C c₀ : ℝ, 0 ≤ C ∧ 2 ≤ c₀ ∧ ∀ {ε c ξ : ℝ}, kindEps kind ε → c₀ ≤ c → 0 < ξ →
    3 * physDelta c ≤ Real.log (π ^ 2 * ξ) → Real.log (π ^ 2 * ξ) ≤ 1 / 4 * Real.log c →
    c⁻¹ * (1 / fctNcK kind h ε c) * physGamma c (physShift ε c) (Real.log (π ^ 2 * ξ)) *
        (physF (physShift ε c) (physL1 (fctWarpT1K kind h) ε c) (Real.log (π ^ 2 * ξ)) -
          physOscDatum kind K4 (fctWarpT1K kind h) (fctWarpAlphaK kind h) ε c (Real.log (π ^ 2 * ξ))) -
      C * (c⁻¹ * uctIfl (Real.log (π ^ 2 * ξ)) * (c⁻¹ + c ^ (-2 : ℝ) * (Real.log (π ^ 2 * ξ)) ^ (-2 : ℝ))) ≤
      warpMainNoRightDensityK kind h ε c ξ

/-- **The kind-indexed far headline** (`fct:warp-asymp` (4), lower-bound form), with the splitting inputs as named hypotheses:
`hNcB` (the normalisation bounds of `N_c`) and `hMain` (the reduction of the normalised density to the phase integral);
both are proved at `.star` (`fctNcBoundsK_star`, `warpMainK_star`), so `fctWarpFar_proved` is unconditional. -/
theorem fctWarpFar_providedK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK kind K4) (hNcB : FctNcBoundsStmtK kind h) (hMain : FctWarpMainStmtK kind h) :
    FctWarpFarStmtK kind h := by
  obtain ⟨C, c₁, hC0, hc164, hcore⟩ := farCoreK kind hK4 h
  obtain ⟨c₂, hc₂8, hred⟩ := hMain
  obtain ⟨c₃, hc₃1, hNc⟩ := hNcB
  obtain ⟨Cz, cz, hz⟩ := fctWarpZeroK_of_solve kind h
  obtain ⟨KL, cL, -, hL1b⟩ := FctSym.physL1_leK kind (fctWarpT1K kind h) ⟨Cz, cz, fun ε c hε hc => (hz ε c hε hc).1⟩
  obtain ⟨Kθ, hKθ⟩ := FctSym.ctTheta1_bound
  have ev : ∀ {p η : ℝ}, 0 < p → 0 < η → ∀ᶠ c : ℝ in atTop, c ^ (-p) ≤ η := fun {p η} hp hη => by
    obtain ⟨c₀, -, hc₀⟩ := FctSym.exists_rpow_neg_le hp hη
    exact eventually_atTop.mpr ⟨c₀, hc₀⟩
  have hev : ∀ᶠ c : ℝ in atTop, (c₁ ≤ c ∧ c₂ ≤ c ∧ c₃ ≤ c ∧ cL ≤ c ∧ Real.exp 16 ≤ c ∧ |Kθ| + 1 ≤ c) ∧
      c ^ (-(2 / 3 : ℝ)) ≤ 1 / (|KL| + 1) := by
    refine ((((eventually_ge_atTop c₁).and (eventually_ge_atTop c₂)).and
      ((eventually_ge_atTop c₃).and (eventually_ge_atTop cL))).and
      ((eventually_ge_atTop (Real.exp 16)).and (eventually_ge_atTop (|Kθ| + 1)))).and
      (ev (p := 2 / 3) (η := 1 / (|KL| + 1)) (by norm_num) (by positivity)) |>.mono ?_
    rintro c ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩, h7⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩
  obtain ⟨c₀, hc₀⟩ := eventually_atTop.mp hev
  refine ⟨4 * |uctCAi| * C / π, max c₀ 2, by positivity, le_max_right _ _, ?_⟩
  intro ε c ξ hε hc hξ hL
  have hc' : c₀ ≤ c := (le_max_left _ _).trans hc
  obtain ⟨⟨F1, F2, F3, F4, F5, F6⟩, F7⟩ := hc₀ c hc'
  have hc0 : 0 < c := by linarith only [F1, hc164]
  have hc1 : 1 ≤ c := by linarith only [F1, hc164]
  set L := Real.log (π ^ 2 * ξ) with hLdef
  have hL4 : 4 ≤ L := by
    have : (16 : ℝ) ≤ Real.log c := by
      calc (16 : ℝ) = Real.log (Real.exp 16) := (Real.log_exp 16).symm
        _ ≤ Real.log c := Real.log_le_log (Real.exp_pos _) F5
    linarith only [hL, this]
  have hL0 : 0 < L := by linarith only [hL4]
  set L1 := fctWarpL1K kind h ε c with hL1def
  have hL1eq : L1 = physL1 (fctWarpT1K kind h) ε c := by
    unfold physL1
    rw [physL1_fctWarpT1K kind h hc0]
  have hL1_1 : |L1| ≤ 1 := by
    have h1 := hL1b ε c hε F4
    rw [← hL1eq] at h1
    refine h1.trans ?_
    calc KL * c ^ (-(2 / 3 : ℝ)) ≤ |KL| * (1 / (|KL| + 1)) :=
          mul_le_mul (le_abs_self _) F7 (Real.rpow_nonneg hc0.le _) (abs_nonneg _)
      _ ≤ 1 := by rw [← div_eq_mul_one_div, div_le_one (by positivity)]; linarith only [(by norm_num : (0 : ℝ) < 1)]
  have hLL1 : L / 2 ≤ L - L1 := by linarith only [(abs_le.mp hL1_1).2, hL4]
  have hLL1pos : 0 < L - L1 := by linarith only [hLL1, hL0]
  have hθ : |ctTheta1 ε / c| ≤ 1 := by
    rw [abs_div, abs_of_pos hc0, div_le_one hc0]
    exact (hKθ ε).trans (le_abs_self _) |>.trans (by linarith only [F6])
  have hu : L - physShift ε c = L - ctTheta1 ε / c := rfl
  set u : ℝ := L - ctTheta1 ε / c with hudef
  have hu0 : 0 < u := by linarith only [(abs_le.mp hθ).2, hL4]
  -- the normalisation
  obtain ⟨hNc1, hNc2⟩ := hNc ε c hε (by linarith only [F3, hc₃1])
  have hNcpos : 0 < fctNcK kind h ε c := by linarith only [hNc1]
  set n : ℝ := 1 / fctNcK kind h ε c with hn
  have hn0 : 0 < n := by positivity
  have hn2 : n ≤ 2 := by
    rw [hn, div_le_iff₀ hNcpos]; linarith only [hNc1]
  -- the identity of the reduction and the core estimate
  have hne : Real.log (π ^ 2 * ξ) ≠ fctWarpL1K kind h ε c := by
    intro hh; linarith only [hh, hLL1, hL0, hLdef]
  have hmain := hred ε c ξ hε (by linarith only [F2, hc₂8]) hξ hne
  have hRe := hcore (ε := ε) (c := c) (L := L) hε F1 hL
  set R := (warpPhaseIntegralK kind K4 ε c L1 (fctWarpAlphaK kind h ε c) L).re with hR
  rw [hmain]
  set p : ℝ := c ^ (1 / 3 : ℝ) / π with hp
  have hp0 : 0 < p := by positivity
  set q : ℝ := |uctCAi| * c ^ (-(5 / 6 : ℝ)) / (L - L1) with hq
  have hq0 : 0 ≤ q := by positivity
  have hX := farMain_eq (c := c) (u := u) (L := L) (L1 := L1) (n := n) hc0 hu0
  rw [← hq, ← hp] at hX
  have hphysF : physF (physShift ε c) (physL1 (fctWarpT1K kind h) ε c) L = (u / (L - L1)) * uctIfl u := by
    unfold physF physShift; rw [← hL1eq]
  rw [hphysF]
  rw [← hX]
  set X : ℝ := (π ^ 2 / 12) * Real.sqrt (π / (c * u)) with hXdef
  set E : ℝ := C * (c ^ (-(3 / 2 : ℝ)) * L⁻¹) with hE
  have hE0 : 0 ≤ E := by positivity
  have hRe' : X - E ≤ R := hRe
  have h1 : n * q * (p * (X - E)) ≤ n * q * (p * R) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRe' hp0.le) (by positivity)
  have hbd : n * q * (p * E) ≤ (4 * |uctCAi| * C / π) * (c ^ 2)⁻¹ * (L ^ 2)⁻¹ := by
    have hq' : q ≤ |uctCAi| * c ^ (-(5 / 6 : ℝ)) * (2 * L⁻¹) := by
      rw [hq, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [inv_le_comm₀ hLL1pos (by positivity), mul_inv, inv_inv]
      linarith only [hLL1]
    have hcc : c ^ (-(5 / 6 : ℝ)) * c ^ (1 / 3 : ℝ) * c ^ (-(3 / 2 : ℝ)) = (c ^ 2)⁻¹ := by
      have e : (-(5 / 6 : ℝ)) + 1 / 3 + -(3 / 2) = -(2 : ℝ) := by norm_num
      rw [← Real.rpow_add hc0, ← Real.rpow_add hc0, e, Real.rpow_neg hc0.le, Real.rpow_two]
    calc n * q * (p * E) ≤ 2 * (|uctCAi| * c ^ (-(5 / 6 : ℝ)) * (2 * L⁻¹)) * (p * E) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hn2 hq' hq0 (by norm_num)) (by positivity)
      _ = (4 * |uctCAi| * C / π) * (c ^ (-(5 / 6 : ℝ)) * c ^ (1 / 3 : ℝ) * c ^ (-(3 / 2 : ℝ))) * (L⁻¹ * L⁻¹) := by
          rw [hp, hE]; ring
      _ = (4 * |uctCAi| * C / π) * (c ^ 2)⁻¹ * (L ^ 2)⁻¹ := by rw [hcc]; ring
  have hexp : n * q * (p * (X - E)) = n * q * (p * X) - n * q * (p * E) := by ring
  linarith only [h1, hbd, hexp]



/-- The star specialisation of the kind-indexed headline reproduces the star statement (checks the named inputs at `.star`). -/
lemma fctWarpFar_star_fromK {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmt K4) : FctWarpFarStmt h :=
  fctWarpFar_providedK StripKernelChoice.star hK4 h (fctNcBoundsK_star hK4 h) (warpMainK_star hK4 h)

/-- info: 'FormalResearch.SignUncertainty.fctWarpFar_providedK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctWarpFar_providedK

/-- info: 'FormalResearch.SignUncertainty.fctWarpFar_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctWarpFar_proved

end FormalResearch.SignUncertainty
