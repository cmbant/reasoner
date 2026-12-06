/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatDefs
public import FormalResearch.SignUncertainty.FctPhysicalBudgetConcrete

/-!
# Band estimates for `h_norm^{ĥ,warp}` on the Fourier side (`fct:ce-band`, component (D) of `main_ce`): statements

Source: `CFT/sign_uncertainty/paper/constant_terms_five.tex`, proof of `fct:ce-band`, paragraph "Band and Airy-window positivity of `ĥ_c`".
For the CE datum `h : FctWarpSolveStmtK .ce K4` (zero pair, `Φ̂_c^{CE}`, `D^{CE}_{τ₁}`), `hhatWarpC h c L = h_norm^{ĥ,warp}(L)`
(`FctHhatDefs`), `s = θ₁^- / c = physShift (-1) c`, `L̃ = L - s`, `δ_L = physDelta c`, `γ = physGamma`, `I_fl^{ĥ} = uctIflHhat`,
`I_osc^{ĥ,D} = hhatIoscD`.  One-sided (lower-bound) forms, as for the `-h` side (`FctWarpMacStmt`, `FctWarpFarStmt`):

* `FctHhatWinStmt`, Airy window `-U ≤ c^{2/3} L/π² ≤ S_w`: `h_norm` is real and `≥ -C_U c^{-4/3}` (`uct:ce-band` (1));
* `FctHhatMidStmt`, middle band `π² S_w c^{-2/3} ≤ L ≤ ¾ δ_L`: `Re h_norm ≥ c_* c^{-1} L^{1/2} - C c^{-13/8}` (the Airy-energy lower bound
  of the CFU/Bleistein computation `(fct:hhat-ref-cfu)` with the dual ratio `(fct:ce-dual-ratio)`; the paper then compares with
  `c^{-4/3} ≲ c^{-1} L^{1/2}`);
* `FctHhatMacStmt`, transition and macroscopic band `¾ δ_L ≤ L ≤ ¼ log c`: `(fct:hhat-mac)` with `sin Θ_c^{ĥ} ≥ -1`,
  `Re h_norm ≥ c^{-1} γ(L̃) (I_fl^{ĥ}(L̃) - I_osc^{ĥ,D}(L̃)) - C (c^{-1} I_fl^{ĥ}(L)(c^{-2} L^{-2} + c^{-1}) + c^{-2} e^L I_osc^{ĥ,D}(L̃)
  + c^{-3/2} 1_{L ≤ 144 δ_L} + c^{-1/4} c^{-2} I_fl(L))`; the error is the paper's corrected error, the phase `Θ_c^{ĥ}` is not named in Lean
  and `γ ≥ 0` for `L ≥ ¾δ_L`, `c ≥ c₀`;
* `FctHhatFarStmt`, far band `L ≥ ¼ log c`: `Re h_norm ≥ c^{-1} I_fl^{ĥ}(L̃) - C c^{-2} L^{-2}` (`uct:ce-band` (1) with `fct:bump-5` (3)).

The bump `B_ĥ` (`(fct:Bh-def)`), the reflected floor, the reflected bump and the `g₁` term of `W̃_{ĥ_c}` are *not* in this file: they are the
assembly step (component (E)).  Class: statements, proved for the CE datum in `FctHhatAmpReg` (`fctHhatFar_ce`), `FctHhatAiry` (`fctHhatWin_ce`), `FctHhatMidRem` (`fctHhatMid_ce`) and `FctHhatCurvAbsorb` (`fctHhatMac_ce`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- `uct:ce-band` (1), Airy window: for fixed `U ≥ 1`, `S_w > 0` there are `C_U` and `c₀` with `h_norm^{ĥ,warp}(L)` real and `≥ -C_U c^{-4/3}`
whenever `-π² U ≤ c^{2/3} L ≤ π² S_w` (equivalently `-U ≤ S_eff ≤ S_w` with `S_eff = c^{2/3}L/π²`), `c ≥ c₀`. -/
def FctHhatWinStmt {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) : Prop :=
  ∀ U S_w : ℝ, 1 ≤ U → 0 < S_w → ∃ C c₀ : ℝ, 0 < C ∧ 60 ≤ c₀ ∧ ∀ {c L : ℝ}, c₀ ≤ c →
    -(π ^ 2 * U) ≤ c ^ (2 / 3 : ℝ) * L → c ^ (2 / 3 : ℝ) * L ≤ π ^ 2 * S_w →
    (hhatWarpC h c L).im = 0 ∧ -(C * c ^ (-(4 / 3 : ℝ))) ≤ (hhatWarpC h c L).re

/-- Middle band `π² S_w c^{-2/3} ≤ L ≤ ¾ δ_L` (CFU chart, `J_ref` of `(fct:hhat-ref-cfu)`, `R_reg = R_sm + R_cusp`, Bleistein coefficients
with `α_1^{ĥ} ã = -3L/10 + ⋯` from `(fct:ce-dual-ratio)`, remainders `O(c^{-13/8})`): `Re h_norm^{ĥ,warp}(L) ≥ c_* c^{-1} L^{1/2} - C c^{-13/8}`. -/
def FctHhatMidStmt {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) : Prop :=
  ∀ S_w : ℝ, 0 < S_w → ∃ cstar C c₀ : ℝ, 0 < cstar ∧ 0 ≤ C ∧ 60 ≤ c₀ ∧ ∀ {c L : ℝ}, c₀ ≤ c →
    π ^ 2 * S_w * c ^ (-(2 / 3 : ℝ)) ≤ L → L ≤ 3 / 4 * physDelta c →
    cstar * (c⁻¹ * Real.sqrt L) - C * c ^ (-(13 / 8 : ℝ)) ≤ (hhatWarpC h c L).re

/-- `(fct:hhat-mac)`, lower-bound form on the transition and macroscopic band `¾ δ_L ≤ L ≤ ¼ log c` (`sin Θ_c^{ĥ} ≥ -1`), with the
paper's corrected error (the relative error `c⁻¹ e^L` of first-order stationary phase multiplies only `I_osc^{ĥ,D}(L̃)`).  The
curvature factor `1 + Δ_curv(τ̃₀)` of the saddle value is absorbed by the `c^{-1/4} c^{-2} I_fl` term via `(fct:curv-tail)`
(`hhatCurvAbsorb_ce` in `FctHhatCurvAbsorb`); proved unconditionally as `fctHhatMac_ce`. -/
def FctHhatMacStmt {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) : Prop :=
  ∃ C c₀ : ℝ, 0 ≤ C ∧ 60 ≤ c₀ ∧ ∀ {c L : ℝ}, c₀ ≤ c →
    3 / 4 * physDelta c ≤ L → L ≤ 1 / 4 * Real.log c →
    c⁻¹ * physGamma c (physShift (-1) c) L *
        (uctIflHhat (L - physShift (-1) c) - hhatIoscD h c (L - physShift (-1) c)) -
      C * (c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹) +
        c ^ (-2 : ℝ) * Real.exp L * hhatIoscD h c (L - physShift (-1) c) +
        c ^ (-(3 / 2 : ℝ)) * (if L ≤ 144 * physDelta c then 1 else 0) + c ^ (-(1 / 4 : ℝ)) * c ^ (-2 : ℝ) * uctIfl L) ≤
      (hhatWarpC h c L).re

/-- Far band `L ≥ ¼ log c`: `Re h_norm^{ĥ,warp}(L) ≥ c^{-1} I_fl^{ĥ}(L̃) - C c^{-2} L^{-2}` (`uct:ce-band` (1)). -/
def FctHhatFarStmt {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) : Prop :=
  ∃ C c₀ : ℝ, 0 ≤ C ∧ 60 ≤ c₀ ∧ ∀ {c L : ℝ}, c₀ ≤ c → 1 / 4 * Real.log c ≤ L →
    c⁻¹ * uctIflHhat (L - physShift (-1) c) - C * (c ^ 2)⁻¹ * (L ^ 2)⁻¹ ≤ (hhatWarpC h c L).re

/-- The four band estimates of `h_norm^{ĥ,warp}` (window, middle, transition and macroscopic, far). -/
def FctHhatBandStmt {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) : Prop :=
  FctHhatWinStmt h ∧ FctHhatMidStmt h ∧ FctHhatMacStmt h ∧ FctHhatFarStmt h

end FormalResearch.SignUncertainty
