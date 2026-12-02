/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatCoreA
public import FormalResearch.SignUncertainty.FctHhatRatioA
public import FormalResearch.SignUncertainty.FctHhatConj
public import FormalResearch.SignUncertainty.FctHhatStmt
public import FormalResearch.SignUncertainty.FctWarpMacStmtA
public import FormalResearch.SignUncertainty.FctNcBoundsK
public import FormalResearch.SignUncertainty.FctWarpMainK

/-!
# The `ĥ` macroscopic band, regime A: the lower bound in the statement's form (`fct:hhat-mac`; component (D) of `main_ce`)

`hhat_assemble` (pure algebra) and `hhatStmtA`: there are `C, c₀, s_a` such that for `3 δ_L ≤ L ≤ R̃(s_a)`

`c⁻¹ γ (I_fl^{ĥ}(L̃) - I_osc^{ĥ,D}(L̃)) - C (c⁻¹ I_fl^{ĥ}(L)(c⁻² L⁻² + c⁻¹ e^L) + c⁻¹ I_osc^{ĥ,D}(L̃) |Δ_curv(τ₀(L̃))|) ≤ Re h_norm^{ĥ,warp}(L)`,
the curvature term being kept explicit (it is the only part not in the paper's error terms; see `FctHhatMacAssemble`).

It combines the saddle estimate `hhatCoreA`, the identification of the saddle modulus with `hhatIoscD` (`hhatRatioA`), the bracket estimate
`muB_bound` and `hhat_assemble`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Real
open scoped Real
open FormalResearch.Asymptotics FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
  FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

/-- Powers of `c` and `u` in the main term. -/
lemma rpow_helpers {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 2 : ℝ)) = c⁻¹ ∧ (c * u) ^ (-(1 / 2 : ℝ)) = c ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ)) ∧
      (c * u) ^ (-3 : ℝ) = (c ^ 3)⁻¹ * (u ^ 3)⁻¹ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.rpow_add hc]; norm_num [Real.rpow_neg_one]
  · exact Real.mul_rpow hc.le hu.le
  · rw [Real.mul_rpow hc.le hu.le, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hc.le, Real.rpow_neg hu.le,
      Real.rpow_natCast, Real.rpow_natCast]

/-- The main term of `hhatCoreA`, normalised by `κ = (π |C_Ai|/4) c^{-1/2}`, is `c⁻¹ I_fl^{ĥ}(u) γ`. -/
lemma hhat_main_term {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    π * |uctCAi| / 4 * c ^ (-(1 / 2 : ℝ)) *
        (Real.sqrt π * ((c * u) ^ (-(1 / 2 : ℝ)) * Real.exp (-u)) * (1 - 5 * π ^ 2 / 96 * c * (c * u) ^ (-3 : ℝ))) =
      c⁻¹ * uctIflHhat u * (1 - 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹) := by
  obtain ⟨h1, h2, h3⟩ := rpow_helpers hc hu
  have hπ : π ^ (3 / 2 : ℝ) = π * Real.sqrt π := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' Real.pi_pos.le (by norm_num)]; norm_num
  unfold uctIflHhat uctAlphaHhat
  rw [h2, h3, hπ]
  have e1 : π * |uctCAi| / 4 * c ^ (-(1 / 2 : ℝ)) * (Real.sqrt π * (c ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ)) * Real.exp (-u)) *
      (1 - 5 * π ^ 2 / 96 * c * ((c ^ 3)⁻¹ * (u ^ 3)⁻¹))) =
      π * |uctCAi| / 4 * Real.sqrt π * (c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 2 : ℝ))) * u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) *
        (1 - 5 * π ^ 2 / 96 * c * ((c ^ 3)⁻¹ * (u ^ 3)⁻¹)) := by ring
  rw [e1, h1]
  have hc0 : c ≠ 0 := hc.ne'
  field_simp

/-- Algebraic core of the error absorption. -/
lemma hhat_err_core {A C1 ρ w ℓ E : ℝ} (hA : 0 ≤ A) (hC1 : 0 ≤ C1) (hρ : 0 < ρ) (hw : 0 < w) (hℓ1 : 1 ≤ ℓ)
    (hwℓ : w ≤ 2 * ℓ) (hE : 0 < E) (hE3 : 1 ≤ 3 * E) :
    A * ρ * (C1 * (ρ * w * (ρ ^ 2 + ρ ^ 4 * w ^ 4) + ρ ^ 3)) ≤
      100 * C1 * A * (ρ ^ 2 * (ℓ * E) * (ρ ^ 4 * ℓ ^ 4 + ρ ^ 2 * E⁻¹)) := by
  have hℓ0 : 0 < ℓ := by linarith only [hℓ1]
  have hRHS : 100 * C1 * A * (ρ ^ 2 * (ℓ * E) * (ρ ^ 4 * ℓ ^ 4 + ρ ^ 2 * E⁻¹)) =
      100 * C1 * A * (ρ ^ 6 * ℓ ^ 5 * E + ρ ^ 4 * ℓ) := by field_simp
  rw [hRHS]
  have hw5 : w ^ 5 ≤ 32 * ℓ ^ 5 := by
    have := pow_le_pow_left₀ hw.le hwℓ 5
    nlinarith only [this]
  have hl5 : ℓ ^ 5 ≤ 3 * (ℓ ^ 5 * E) := by nlinarith only [mul_le_mul_of_nonneg_left hE3 (pow_nonneg hℓ0.le 5)]
  have hρ4 : 0 < ρ ^ 4 := by positivity
  have hρ6 : 0 < ρ ^ 6 := by positivity
  have e1 : A * ρ * (C1 * (ρ * w * (ρ ^ 2 + ρ ^ 4 * w ^ 4) + ρ ^ 3)) =
      A * C1 * (ρ ^ 4 * w + ρ ^ 6 * w ^ 5 + ρ ^ 4) := by ring
  rw [e1]
  have h1 : ρ ^ 4 * w ≤ 2 * (ρ ^ 4 * ℓ) := by nlinarith only [mul_le_mul_of_nonneg_left hwℓ hρ4.le]
  have h2 : ρ ^ 6 * w ^ 5 ≤ 96 * (ρ ^ 6 * ℓ ^ 5 * E) := by
    nlinarith only [mul_le_mul_of_nonneg_left hw5 hρ6.le, mul_le_mul_of_nonneg_left hl5 hρ6.le]
  have h3 : ρ ^ 4 ≤ ρ ^ 4 * ℓ := by nlinarith only [mul_le_mul_of_nonneg_left hℓ1 hρ4.le]
  have hAC : 0 ≤ A * C1 := mul_nonneg hA hC1
  have hP : 0 ≤ ρ ^ 6 * ℓ ^ 5 * E := by positivity
  have hQ : 0 ≤ ρ ^ 4 * ℓ := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) hAC, mul_nonneg hAC hP, mul_nonneg hAC hQ]

lemma uctAlphaHhat_pos : 0 < uctAlphaHhat := by
  unfold uctAlphaHhat
  have : 0 < |uctCAi| := abs_pos.mpr uctCAi_ne
  positivity

/-- The `ĥ` endpoint and right-piece errors of `hhatCoreA`, normalised by `κ`, are absorbed by `c⁻¹ I_fl^{ĥ}(L)(c⁻²L⁻² + c⁻¹e^L)`
(`L ≤ 1`, `u ≥ L/2`). -/
lemma hhat_err_term {c u L C1 : ℝ} (hc : 0 < c) (hu : 0 < u) (hL : 0 < L) (hL1 : L ≤ 1) (huL : L / 2 ≤ u) (hC1 : 0 ≤ C1) :
    π * |uctCAi| / 4 * c ^ (-(1 / 2 : ℝ)) *
        (C1 * ((c * u) ^ (-(1 / 2 : ℝ)) * (c⁻¹ + ((c * u) ^ 2)⁻¹) + c ^ (-(3 / 2 : ℝ)))) ≤
      (100 * C1 * (π * |uctCAi| / 4) / uctAlphaHhat) *
        (c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹ * Real.exp L)) := by
  obtain ⟨h1, h2, -⟩ := rpow_helpers hc hu
  have hα := uctAlphaHhat_pos
  set ρ : ℝ := c ^ (-(1 / 2 : ℝ)) with hρ
  set w : ℝ := u ^ (-(1 / 2 : ℝ)) with hw
  set ℓ : ℝ := L ^ (-(1 / 2 : ℝ)) with hℓ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hc _
  have hw0 : 0 < w := Real.rpow_pos_of_pos hu _
  have hℓ0 : 0 < ℓ := Real.rpow_pos_of_pos hL _
  have hρ2 : ρ ^ 2 = c⁻¹ := by rw [pow_two]; exact h1
  have hw2 : w ^ 2 = u⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hu.le]; norm_num [Real.rpow_neg_one]
  have hℓ2 : ℓ ^ 2 = L⁻¹ := by
    rw [hℓ, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]; norm_num [Real.rpow_neg_one]
  have hc32 : c ^ (-(3 / 2 : ℝ)) = ρ ^ 3 := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
  have hc2 : c ^ (-2 : ℝ) = ρ ^ 4 := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
  have hL2 : L ^ (-2 : ℝ) = ℓ ^ 4 := by
    rw [hℓ, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]; norm_num
  have hcu2 : ((c * u) ^ 2)⁻¹ = ρ ^ 4 * w ^ 4 := by
    have : ρ ^ 4 = (c⁻¹) ^ 2 := by rw [← hρ2]; ring
    have h4 : w ^ 4 = (u⁻¹) ^ 2 := by rw [← hw2]; ring
    rw [this, h4, mul_pow, mul_inv, inv_pow, inv_pow]
  have hℓ1 : 1 ≤ ℓ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hL hL1 (by norm_num)
  have hwℓ : w ≤ 2 * ℓ := by
    have hsq : w ^ 2 ≤ (2 * ℓ) ^ 2 := by
      rw [hw2, mul_pow, hℓ2]
      have : u⁻¹ ≤ (L / 2)⁻¹ := inv_anti₀ (by positivity) huL
      calc u⁻¹ ≤ (L / 2)⁻¹ := this
        _ = 2 ^ 2 * L⁻¹ / 2 := by field_simp
        _ ≤ _ := by nlinarith only [inv_pos.mpr hL]
    exact (pow_le_pow_iff_left₀ hw0.le (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp hsq
  set E : ℝ := Real.exp (-L) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE3 : 1 ≤ 3 * E := by
    have h1' : Real.exp (-1) ≤ E := Real.exp_le_exp.mpr (by linarith only [hL1])
    have h2' : Real.exp 1 < 3 := lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num)
    have h3' : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have h4' : 0 < Real.exp (-1) := Real.exp_pos _
    nlinarith only [h1', h2', h3', h4', Real.exp_pos 1]
  have hexpL : Real.exp L = E⁻¹ := by rw [hE, Real.exp_neg, inv_inv]
  have hcore := hhat_err_core (A := π * |uctCAi| / 4) (C1 := C1) (by positivity) hC1 hρ0 hw0 hℓ1 hwℓ hE0 hE3
  rw [h2, hexpL, hc2, hL2, hc32, hcu2, ← hρ2]
  unfold uctIflHhat
  rw [show uctAlphaHhat * L ^ (-(1 / 2 : ℝ)) * Real.exp (-L) = uctAlphaHhat * (ℓ * E) by rw [hℓ, hE]; ring]
  have : (100 * C1 * (π * |uctCAi| / 4) / uctAlphaHhat) *
      (ρ ^ 2 * (uctAlphaHhat * (ℓ * E)) * (ρ ^ 4 * ℓ ^ 4 + ρ ^ 2 * E⁻¹)) =
      100 * C1 * (π * |uctCAi| / 4) * (ρ ^ 2 * (ℓ * E) * (ρ ^ 4 * ℓ ^ 4 + ρ ^ 2 * E⁻¹)) := by
    field_simp
  rw [this]
  exact hcore

/-- Sharp error absorption for `L ≤ 1`, `u ≥ L/2`: drops the `e^L` factor since `e^L ≤ 3`. -/
lemma hhat_err_term_sharp {c u L C1 : ℝ} (hc : 0 < c) (hu : 0 < u) (hL : 0 < L) (hL1 : L ≤ 1) (huL : L / 2 ≤ u) (hC1 : 0 ≤ C1) :
    π * |uctCAi| / 4 * c ^ (-(1 / 2 : ℝ)) *
        (C1 * ((c * u) ^ (-(1 / 2 : ℝ)) * (c⁻¹ + ((c * u) ^ 2)⁻¹) + c ^ (-(3 / 2 : ℝ)))) ≤
      (300 * C1 * (π * |uctCAi| / 4) / uctAlphaHhat) *
        (c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹)) := by
  have h1 := hhat_err_term hc hu hL hL1 huL hC1
  have hα := uctAlphaHhat_pos
  have hI0 : 0 ≤ c⁻¹ * uctIflHhat L := by unfold uctIflHhat; positivity
  have hexp3 : Real.exp L ≤ 3 :=
    (Real.exp_le_exp.mpr hL1).trans (lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num)).le
  have hQ : c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹ * Real.exp L ≤ 3 * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹) := by
    have h0 : 0 ≤ c ^ (-2 : ℝ) * L ^ (-2 : ℝ) := by positivity
    have hci : 0 ≤ c⁻¹ := by positivity
    nlinarith only [h0, hci, hexp3]
  calc _ ≤ (100 * C1 * (π * |uctCAi| / 4) / uctAlphaHhat) *
            (c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹ * Real.exp L)) := h1
    _ ≤ (100 * C1 * (π * |uctCAi| / 4) / uctAlphaHhat) *
          (c⁻¹ * uctIflHhat L * (3 * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹))) := by
        gcongr
    _ = _ := by ring

/-- `I_osc^{ĥ}(u) ≤ K₀ u^{-1/2}` while `τ₀(u) ≤ 1/8`. -/
lemma uctIoscH_le : ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ {u : ℝ}, 0 < u → tau0 u ≤ 1 / 8 → uctIoscH u ≤ K0 * u ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨ml, hml, hlow⟩ := uct_m_lower_small
  obtain ⟨Cu, hCu, hup⟩ := uct_m_upper_small
  refine ⟨uctAlphaOsc * (π ^ 2 / 4) / ml * Real.sqrt Cu, by unfold uctAlphaOsc; positivity, fun {u} hu hτ8 => ?_⟩
  have hτ0 : 0 < tau0 u := tau0_pos hu
  set τ := tau0 u with hτdef
  have hmτ : uctM τ = u := ceEll_tau0 hu
  have hτm : τ ∈ Ioc (0 : ℝ) (1 / 8) := ⟨hτ0, hτ8⟩
  have h1 : ml * τ ≤ uctMderiv τ := (hlow τ hτm).2
  have h2 : u ≤ Cu * τ ^ 2 := by rw [← hmτ]; exact hup τ hτm
  have hMp : 0 < uctMderiv τ := uctMderiv_pos hτ0
  have hre : (uctHCE (1 + (τ : ℂ) * Complex.I)).re ≤ π ^ 2 / 4 := by
    rw [uctHCE_one_add_re]
    have : 1 ≤ Real.cosh (π * τ / 2) := Real.one_le_cosh _
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [this, sq_nonneg (Real.cosh (π * τ / 2) - 1), sq_nonneg π]
  have hinv : 1 / τ ≤ Real.sqrt Cu * u ^ (-(1 / 2 : ℝ)) := by
    have hw0 : 0 < u ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hu _
    have hw2 : (u ^ (-(1 / 2 : ℝ))) ^ 2 = u⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]; norm_num [Real.rpow_neg_one]
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp ?_
    rw [mul_pow, hw2, Real.sq_sqrt hCu.le, div_pow, one_pow, div_le_iff₀ (by positivity)]
    rw [mul_comm, ← div_eq_mul_inv, ← mul_div_assoc, le_div_iff₀ hu]
    nlinarith only [h2]
  unfold uctIoscH
  rw [← hτdef]
  have hα0 : 0 ≤ uctAlphaOsc := by unfold uctAlphaOsc; positivity
  calc uctAlphaOsc * (uctHCE (1 + (τ : ℂ) * Complex.I)).re / uctMderiv τ
      ≤ uctAlphaOsc * (π ^ 2 / 4) / (ml * τ) := by
        gcongr
    _ = uctAlphaOsc * (π ^ 2 / 4) / ml * (1 / τ) := by field_simp
    _ ≤ uctAlphaOsc * (π ^ 2 / 4) / ml * (Real.sqrt Cu * u ^ (-(1 / 2 : ℝ))) := by gcongr
    _ = _ := by ring

/-- **Pure algebra of the `ĥ` regime-A assembly**: from `X - S B - C₁E ≤ Re J` (`κ X = c⁻¹ I γ`), `κ S ≤ (1 + C_r c⁻¹)(1 + Δ) c⁻¹ D`
(`|Δ| ≤ 1/2`, `C_r c⁻¹ ≤ 1`), `0 ≤ B ≤ γ + C_b Q`, `κ C₁ E ≤ C_f c⁻¹ I_L Q'`, `D ≤ C_d I_L`, `c⁻¹ ≤ Q'`: the lower bound for `κ Re J`,
with the curvature term `c⁻¹ D |Δ|` kept explicit. -/
lemma hhat_assemble {c κ γ I D IL Q Q' Δ Cr Cb Cd Cfl X RJ S B E1 C1 : ℝ}
    (hc : 0 < c) (hκ : 0 < κ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hD0 : 0 ≤ D) (hB0 : 0 ≤ B)
    (hB : B ≤ γ + Cb * Q) (hCb : 0 ≤ Cb) (hQ0 : 0 ≤ Q) (hQQ : Q ≤ Q') (hcQ : c⁻¹ ≤ Q')
    (hcore : X - S * B - C1 * E1 ≤ RJ) (hX : κ * X = c⁻¹ * I * γ)
    (hΔ : |Δ| ≤ 1 / 2) (hS : κ * S ≤ (1 + Cr * c⁻¹) * (1 + Δ) * (c⁻¹ * D)) (hCr : 0 ≤ Cr) (hCrc : Cr * c⁻¹ ≤ 1)
    (hE : κ * (C1 * E1) ≤ Cfl * (c⁻¹ * IL * Q')) (hDI : D ≤ Cd * IL) (hIL : 0 ≤ IL) (hCd : 0 ≤ Cd)
    (hCfl : 0 ≤ Cfl) (hQ'0 : 0 ≤ Q') :
    c⁻¹ * γ * (I - D) - (3 * Cb * Cd + Cfl + 2 * Cr * Cd) * (c⁻¹ * IL * Q') - c⁻¹ * D * |Δ| ≤ κ * RJ := by
  have hci : 0 < c⁻¹ := inv_pos.mpr hc
  obtain ⟨hΔ1, hΔ2⟩ := abs_le.mp hΔ
  have hΔa : Δ ≤ |Δ| := le_abs_self Δ
  have hP0 : 0 ≤ c⁻¹ * D := by positivity
  have hF0 : 0 ≤ (1 + Cr * c⁻¹) * (1 + Δ) := by nlinarith only [hΔ1, mul_nonneg hCr hci.le]
  have hF3 : (1 + Cr * c⁻¹) * (1 + Δ) ≤ 3 := by nlinarith only [hΔ2, hCrc, mul_nonneg hCr hci.le, hΔ1]
  have hFe : (1 + Cr * c⁻¹) * (1 + Δ) ≤ 1 + |Δ| + 2 * (Cr * c⁻¹) := by
    nlinarith only [hΔa, hΔ2, hCrc, mul_nonneg hCr hci.le, hΔ1, abs_nonneg Δ]
  have h1 : κ * (X - S * B - C1 * E1) ≤ κ * RJ := mul_le_mul_of_nonneg_left hcore hκ.le
  have h2 : κ * (X - S * B - C1 * E1) = κ * X - (κ * S) * B - κ * (C1 * E1) := by ring
  have h3 : (κ * S) * B ≤ ((1 + Cr * c⁻¹) * (1 + Δ) * (c⁻¹ * D)) * B := mul_le_mul_of_nonneg_right hS hB0
  have h4 : ((1 + Cr * c⁻¹) * (1 + Δ) * (c⁻¹ * D)) * B ≤
      ((1 + Cr * c⁻¹) * (1 + Δ) * (c⁻¹ * D)) * (γ + Cb * Q) :=
    mul_le_mul_of_nonneg_left hB (mul_nonneg hF0 hP0)
  set F : ℝ := (1 + Cr * c⁻¹) * (1 + Δ) with hF
  have h5 : F * (c⁻¹ * D) * (γ + Cb * Q) = F * (c⁻¹ * D) * γ + F * (c⁻¹ * D) * (Cb * Q) := by ring
  have h6 : F * (c⁻¹ * D) * γ ≤ c⁻¹ * D * γ + |Δ| * (c⁻¹ * D) + 2 * (Cr * c⁻¹) * (c⁻¹ * D) := by
    have a1 : F * (c⁻¹ * D) ≤ (1 + |Δ| + 2 * (Cr * c⁻¹)) * (c⁻¹ * D) := mul_le_mul_of_nonneg_right hFe hP0
    have a2 : F * (c⁻¹ * D) * γ ≤ (1 + |Δ| + 2 * (Cr * c⁻¹)) * (c⁻¹ * D) * γ := mul_le_mul_of_nonneg_right a1 hγ0
    have a3 : 0 ≤ (|Δ| + 2 * (Cr * c⁻¹)) * (c⁻¹ * D) := by positivity
    nlinarith only [a2, a3, mul_le_mul_of_nonneg_left hγ1 a3, mul_nonneg hP0 hγ0]
  have h7 : F * (c⁻¹ * D) * (Cb * Q) ≤ 3 * (c⁻¹ * D) * (Cb * Q') := by
    have : F * (c⁻¹ * D) ≤ 3 * (c⁻¹ * D) := mul_le_mul_of_nonneg_right hF3 hP0
    exact mul_le_mul this (mul_le_mul_of_nonneg_left hQQ hCb) (by positivity) (by positivity)
  have h8 : c⁻¹ * D * (Cb * Q') ≤ Cb * Cd * (c⁻¹ * IL * Q') := by
    have : c⁻¹ * D ≤ c⁻¹ * (Cd * IL) := mul_le_mul_of_nonneg_left hDI hci.le
    nlinarith only [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ Cb * Q')]
  have h9 : 2 * (Cr * c⁻¹) * (c⁻¹ * D) ≤ 2 * Cr * Cd * (c⁻¹ * IL * Q') := by
    have a1 : c⁻¹ * D ≤ c⁻¹ * (Cd * IL) := mul_le_mul_of_nonneg_left hDI hci.le
    have a2 : (c⁻¹ * D) * c⁻¹ ≤ (c⁻¹ * (Cd * IL)) * Q' := mul_le_mul a1 hcQ hci.le (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ 2 * Cr)]
  have hP1 : 0 ≤ c⁻¹ * IL * Q' := by positivity
  nlinarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, hX, hE, mul_nonneg hCb hCd, mul_nonneg (mul_nonneg hCb hCd) hP1,
    mul_nonneg hCfl hP1, mul_nonneg hCr hCd, mul_nonneg (mul_nonneg hCr hCd) hP1]

/-- `u^{-1/2} ≤ 2 L^{-1/2}` when `L/2 ≤ u`. -/
lemma rpow_neg_half_le {u L : ℝ} (hL : 0 < L) (huL : L / 2 ≤ u) : u ^ (-(1 / 2 : ℝ)) ≤ 2 * L ^ (-(1 / 2 : ℝ)) := by
  have hu : 0 < u := lt_of_lt_of_le (by positivity) huL
  have hw0 : 0 < u ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hu _
  have hℓ0 : 0 < L ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hL _
  have hw2 : (u ^ (-(1 / 2 : ℝ))) ^ 2 = u⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]; norm_num [Real.rpow_neg_one]
  have hℓ2 : (L ^ (-(1 / 2 : ℝ))) ^ 2 = L⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]; norm_num [Real.rpow_neg_one]
  refine (pow_le_pow_iff_left₀ hw0.le (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp ?_
  rw [hw2, mul_pow, hℓ2]
  have : u⁻¹ ≤ (L / 2)⁻¹ := inv_anti₀ (by positivity) huL
  calc u⁻¹ ≤ (L / 2)⁻¹ := this
    _ = 2 ^ 2 * L⁻¹ / 2 := by field_simp
    _ ≤ _ := by nlinarith only [inv_pos.mpr hL]

/-- `1 ≤ 3 e^{-L}` for `L ≤ 1`. -/
lemma one_le_three_mul_exp_neg {L : ℝ} (hL1 : L ≤ 1) : 1 ≤ 3 * Real.exp (-L) := by
  have h1' : Real.exp (-1) ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith only [hL1])
  have h2' : Real.exp 1 < 3 := lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num)
  have h3' : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have h4' : 0 < Real.exp (-1) := Real.exp_pos _
  nlinarith only [h1', h2', h3', h4', Real.exp_pos 1]

set_option maxHeartbeats 6400000 in
/-- **Sharp regime A of the `ĥ` macroscopic band** (drops the `e^L` factor on `L ≤ R̃(s_a) ≤ 1`). -/
theorem hhatStmtA_sharp {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK StripKernelChoice.ce K4) :
    ∃ C c₀ sa : ℝ, 0 ≤ C ∧ 2 ≤ c₀ ∧ 0 < sa ∧ sa ≤ 1 / 10 ∧
      ∀ {c L : ℝ}, c₀ ≤ c → 3 / 4 * physDelta c ≤ L →
        L ≤ farRt StripKernelChoice.ce K4 (-1) c (fctWarpAlphaK StripKernelChoice.ce h (-1) c) sa →
        c⁻¹ * physGamma c (physShift (-1) c) L *
            (uctIflHhat (L - physShift (-1) c) - hhatIoscD h c (L - physShift (-1) c)) -
          C * (c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹) +
            c⁻¹ * hhatIoscD h c (L - physShift (-1) c) *
              |stripDeltaCurv c (fctThetaD (v0 StripKernelChoice.ce K4 (c ^ (-(1 / 4 : ℝ))))) (tau0 (L - physShift (-1) c))|) ≤
          (hhatWarpC h c L).re := by
  obtain ⟨KL, cP, hKL0, hcP16, hP⟩ := macPre StripKernelChoice.ce hK4 h (fctNcBoundsK_ce hK4 h) (warpMainStmtK_ce hK4 h)
  obtain ⟨C1, sm, cC, Kk, Kk', Kk'', hC10, hsm0, hsm1, hcC, hKk0, hKk'0, hKk''0, hcore⟩ := hhatCoreA hK4 h KL hKL0
  obtain ⟨Cr, cR, hCr0, hcR16, hratio⟩ := hhatRatioA hK4 h
  obtain ⟨Kc, cK, hKc0, hcK16, hcancel⟩ := macCancel StripKernelChoice.ce K4 hK4
  obtain ⟨Kq, hKq0, hquad⟩ := quad_rel
  obtain ⟨τv, hτv0, hvb⟩ := vTotal_bounds StripKernelChoice.ce
  obtain ⟨Mv, hMv0, hvbd⟩ := hvb K4 hK4
  obtain ⟨Kθ, hKθ⟩ := FctSym.ctTheta1_bound
  obtain ⟨cB, hcB16, hbasic⟩ := mac_basic StripKernelChoice.ce K4 hK4 KL
  obtain ⟨K0, hK00, hK0⟩ := uctIoscH_le
  obtain ⟨cW, hcW60, hW⟩ := hhatWarpC_eq_phaseInt hK4 h
  have hKq1 : 0 < Kq + 1 := by linarith only [hKq0]
  obtain ⟨Cb, hCb0, hmuB⟩ := muB_bound Kk Kk' Kk'' K4 1 (4 * Kc + 2 * Kq) hKk0 hKk'0 hKk''0 hK4 zero_le_one (by positivity)
  have hα0 := uctAlphaHhat_pos
  set sa : ℝ := min sm (1 / (160 * (Kq + 1))) with hsadef
  have hsa0 : 0 < sa := lt_min hsm0 (by positivity)
  have hsa_sm : sa ≤ sm := min_le_left _ _
  have hsa_q : sa ≤ 1 / (160 * (Kq + 1)) := min_le_right _ _
  have hsa10 : sa ≤ 1 / 10 := hsa_sm.trans hsm1
  have hA : 0 < |uctCAi| := abs_pos.mpr uctCAi_ne
  have ev : ∀ {p η : ℝ}, 0 < p → 0 < η → ∃ M : ℝ, ∀ c : ℝ, M ≤ c → c ^ (-p) ≤ η := fun {p η} hp hη => by
    obtain ⟨M, -, hM⟩ := FctSym.exists_rpow_neg_le hp hη
    exact ⟨M, hM⟩
  obtain ⟨M1, hM1⟩ := ev (p := 1 / 4) (η := min τv (1 / 100)) (by norm_num) (lt_min hτv0 (by norm_num))
  obtain ⟨M2, hM2⟩ := ev (p := 1 / 4) (η := sa) (by norm_num) hsa0
  obtain ⟨M3, hM3⟩ := ev (p := 1 / 4) (η := 1 / (80 * (Kc + 1))) (by norm_num) (by positivity)
  obtain ⟨M4, hM4⟩ := ev (p := 1 / 2) (η := min (1 / 10000) (3 / (64 * (|Kθ| + 1)))) (by norm_num)
    (lt_min (by norm_num) (by positivity))
  obtain ⟨M5, hM5⟩ := ev (p := 1 / 6) (η := 3 / (16 * (KL + 1))) (by norm_num) (by positivity)
  obtain ⟨M6, hM6⟩ := ev (p := 1 / 4) (η := 1 / (Cr + 1)) (by norm_num) (by positivity)
  set Cd : ℝ := 6 * Real.exp Mv * K0 / uctAlphaHhat with hCd
  have hCd0 : 0 ≤ Cd := by positivity
  set Cfl : ℝ := 300 * C1 * (π * |uctCAi| / 4) / uctAlphaHhat with hCfl
  have hCfl0 : 0 ≤ Cfl := by positivity
  refine ⟨3 * Cb * Cd + Cfl + 2 * Cr * Cd + 1,
    max (max (max cP cC) (max cR cK)) (max (max cW cB) (max (max M1 M2) (max (max M3 M6) (max M4 (max M5 2))))), sa,
    by positivity, ?_, hsa0, hsa10, ?_⟩
  · exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_right M5 2)))))
  intro c L hc hL3 hLs
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcP, hcC'⟩, ⟨hcR', hcK'⟩⟩, ⟨⟨hcW, hcB⟩, ⟨⟨hM1c, hM2c⟩, ⟨⟨hM3c, hM6c⟩, hM4c, hM5c, hc2⟩⟩⟩⟩ := hc
  have hc0 : 0 < c := by linarith only [hc2]
  have hc1 : 1 ≤ c := by linarith only [hc2]
  set t : ℝ := c ^ (-(1 / 4 : ℝ)) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hc0 _
  have ht1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  obtain ⟨hr2, hr6, hr8, hci, hr56⟩ := mac_rpow hc0 ht
  have hct : t ^ 4 * c = 1 := by rw [← hci, inv_mul_cancel₀ hc0.ne']
  obtain ⟨hL1b, hαb, -, -, -, -⟩ := hP (ε := -1) (ξ := 1) rfl hcP one_pos
  set L1 : ℝ := fctWarpL1K StripKernelChoice.ce h (-1) c with hL1def
  set α : ℝ := fctWarpAlphaK StripKernelChoice.ce h (-1) c with hαdef
  obtain ⟨hτD, hK4t, hL13, hα2⟩ := hbasic hcB hL1b hαb
  have hτsa : t ≤ 2 * sa := by linarith only [hM2 c hM2c, hsa0]
  have hadm : hhatAdm h K4 c L1 α := ⟨rfl, rfl, rfl⟩
  obtain ⟨s, μ, hτs, hssa, hLs', hμ, hμ16, hL24, hL8, hL12, hcore'⟩ :=
    hcore (u := L - ctTheta1 (-1) / c) hcC' hadm hL1b hαb hL3 hτsa hsa_sm hLs rfl
  set u : ℝ := L - ctTheta1 (-1) / c with hu
  have hs0 : 0 < s := by linarith only [ht0, hτs]
  have hs10 : s ≤ 1 / 10 := hssa.trans hsa10
  have hudef : u = farRt StripKernelChoice.ce K4 (-1) c α s - ctTheta1 (-1) / c := by rw [hu, hLs']
  set R' : ℝ := deriv (farRt StripKernelChoice.ce K4 (-1) c α) s with hR'
  set τ : ℝ := tau0 u with hτdef
  obtain ⟨⟨hτ1, hτ2, hd⟩, ⟨hu_half, hR_half, hpM, hqM, hΔ⟩, hcan⟩ :=
    hcancel rfl hcK' hτD hK4t hαb hτs hs10 hudef hτdef hR'
  obtain ⟨hu0, hR0, hratioA⟩ := hratio hcR' hadm hτD hK4t hαb hτs hs10 hudef hτdef hR' hμ
  have hMpos : 0 < uctM s := uctM_pos hs0
  have hM'pos : 0 < uctMderiv s := uctMderiv_pos hs0
  have hs160 : s ≤ 1 / 160 := by
    refine (hssa.trans hsa_q).trans ?_
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hKq0])
  have hs8 : s ≤ 1 / 8 := by linarith only [hs160]
  -- the closeness parameter `e`
  have hKt3 : Kc * t ^ 3 ≤ 1 / 80 := by
    have h1 : t ≤ 1 / (80 * (Kc + 1)) := hM3 c hM3c
    have h2 : t ^ 3 ≤ t := pow_le_of_le_one ht0.le ht1 (by norm_num)
    have h3 : Kc * t ≤ 1 / 80 := by
      calc Kc * t ≤ Kc * (1 / (80 * (Kc + 1))) := mul_le_mul_of_nonneg_left h1 hKc0
        _ ≤ 1 / 80 := by
          rw [← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hKc0]
    nlinarith only [mul_le_mul_of_nonneg_left h2 hKc0, h3]
  have hKs2 : 2 * Kq * s ^ 2 ≤ 1 / 80 := by
    have h1 : Kq * s ≤ 1 / 160 := by
      calc Kq * s ≤ Kq * (1 / (160 * (Kq + 1))) := mul_le_mul_of_nonneg_left (hssa.trans hsa_q) hKq0
        _ ≤ 1 / 160 := by
          rw [← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hKq0]
    nlinarith only [mul_le_mul h1 hs160 hs0.le (by norm_num : (0 : ℝ) ≤ 1 / 160), hKq0]
  set e : ℝ := Kc * t ^ 3 + 2 * Kq * s ^ 2 with hedef
  have hKt0 : 0 ≤ Kc * t ^ 3 := by positivity
  have hK20 : 0 ≤ 2 * Kq * s ^ 2 := by positivity
  have he0 : 0 ≤ e := by linarith only [hKt0, hK20]
  have he40 : e ≤ 1 / 40 := by linarith only [hKt3, hKs2]
  have hts2 : t ^ 3 ≤ 4 * s ^ 2 := by
    have h1 : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
    have h2 : t ^ 2 ≤ 4 * s ^ 2 := by nlinarith only [pow_le_pow_left₀ ht0.le hτs 2]
    linarith only [h1, h2]
  have heK : e ≤ (4 * Kc + 2 * Kq) * s ^ 2 := by
    have := mul_le_mul_of_nonneg_left hts2 hKc0
    nlinarith only [this]
  have hpi := Real.pi_pos
  have hpi9 : 9 < π ^ 2 := by nlinarith only [Real.pi_gt_three]
  have hpi10 : π ^ 2 < 10 := by nlinarith only [Real.pi_lt_d2, Real.pi_pos]
  have h1 : |u / uctM s - 1| ≤ e := by
    have : u / uctM s - 1 = (u - uctM s) / uctM s := by field_simp
    rw [this]; linarith only [hpM, hK20]
  have h3 : |R' / uctMderiv s - 1| ≤ e := by
    have : R' / uctMderiv s - 1 = (R' - uctMderiv s) / uctMderiv s := by field_simp
    rw [this]; linarith only [hqM, hK20]
  obtain ⟨hq1, hq2⟩ := hquad hs0 hs8
  have h2 : |uctM s / (π ^ 2 / 12 * s ^ 2) - 1| ≤ e := by
    have hq : 0 < π ^ 2 / 12 * s ^ 2 := by positivity
    have : uctM s / (π ^ 2 / 12 * s ^ 2) - 1 = (uctM s - π ^ 2 / 12 * s ^ 2) / (π ^ 2 / 12 * s ^ 2) := by
      field_simp
    rw [this, abs_div, abs_of_pos hq, div_le_iff₀ hq]
    have hs4 : 0 ≤ Kq * s ^ 4 := by positivity
    have : 2 * Kq * s ^ 2 * (π ^ 2 / 12 * s ^ 2) ≤ e * (π ^ 2 / 12 * s ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [hKt0]) hq.le
    nlinarith only [this, hq1, hs4, hpi9]
  have h4 : |uctMderiv s / (π ^ 2 / 6 * s) - 1| ≤ e := by
    have hq : 0 < π ^ 2 / 6 * s := by positivity
    have : uctMderiv s / (π ^ 2 / 6 * s) - 1 = (uctMderiv s - π ^ 2 / 6 * s) / (π ^ 2 / 6 * s) := by
      field_simp
    rw [this, abs_div, abs_of_pos hq, div_le_iff₀ hq]
    have hs3 : 0 ≤ Kq * s ^ 3 := by positivity
    have : 2 * Kq * s ^ 2 * (π ^ 2 / 6 * s) ≤ e * (π ^ 2 / 6 * s) :=
      mul_le_mul_of_nonneg_right (by linarith only [hKt0]) hq.le
    nlinarith only [this, hq2, hs3, hpi9]
  have hcinv : c⁻¹ = t ^ 4 := hci
  have hBk := hmuB (c := c) (s := s) (t := t) (L := L) (u := u) (R' := R') (M := uctM s) (M' := uctMderiv s)
    (μ := μ) (e := e) (W := c⁻¹ * s ^ 2 + (c * s)⁻¹) hc0 ht0 hct hτs hs10 hL24 hL8 hμ hμ16 hu0 hR0 hMpos hM'pos
    he0 he40 heK h1 h2 h3 h4 (by positivity) (by
      rw [hcinv, mul_inv, hcinv, ← div_eq_mul_inv]
      have : 0 ≤ s ^ 6 := by positivity
      nlinarith only [this, pow_pos ht0 4, pow_pos hs0 2, (by positivity : 0 ≤ t ^ 4 / s)] )
  -- sizes
  have hs2 : 0 < s ^ 2 := pow_pos hs0 2
  have hLpos : 0 < L := by nlinarith only [hL24, hpi9, sq_nonneg s, hs0, hs2]
  have hL1le : L ≤ 1 := by nlinarith only [hL8, hpi10, hs160, hs0, hs2]
  have hLs38 : 3 / 8 * s ^ 2 ≤ L := by nlinarith only [hL24, hpi9, hs2]
  have ht2s : t ^ 2 ≤ 4 * s ^ 2 := by nlinarith only [pow_le_pow_left₀ ht0.le hτs 2]
  have hLt : 3 / 32 * t ^ 2 ≤ L := by nlinarith only [hLs38, ht2s]
  have ht2le : t ^ 2 ≤ min (1 / 10000) (3 / (64 * (|Kθ| + 1))) := by rw [← hr2]; exact hM4 c hM4c
  have ht2a : t ^ 2 ≤ 1 / 10000 := ht2le.trans (min_le_left _ _)
  have ht2b : t ^ 2 ≤ 3 / (64 * (|Kθ| + 1)) := ht2le.trans (min_le_right _ _)
  have hθc : |ctTheta1 (-1) / c| ≤ 3 / 64 * t ^ 2 := by
    rw [abs_div, abs_of_pos hc0, div_eq_mul_inv, hci]
    have h1 : |ctTheta1 (-1)| ≤ |Kθ| := (hKθ (-1)).trans (le_abs_self _)
    have h2 : |Kθ| * t ^ 2 ≤ 3 / 64 := by
      calc |Kθ| * t ^ 2 ≤ |Kθ| * (3 / (64 * (|Kθ| + 1))) := mul_le_mul_of_nonneg_left ht2b (abs_nonneg _)
        _ ≤ 3 / 64 := by
          rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [abs_nonneg Kθ]
    have h3 : |ctTheta1 (-1)| * t ^ 4 ≤ |Kθ| * t ^ 4 := mul_le_mul_of_nonneg_right h1 (by positivity)
    have h4 : |Kθ| * t ^ 4 = (|Kθ| * t ^ 2) * t ^ 2 := by ring
    nlinarith only [h3, h4, mul_le_mul_of_nonneg_right h2 (sq_nonneg t)]
  have hu2 : L / 2 ≤ u := by
    have := (abs_le.mp hθc).2
    rw [hu]; linarith only [this, hLt]
  have hu4 : 3 * t ^ 2 / 64 ≤ u := by linarith only [hu2, hLt]
  have hγ0 : 0 ≤ 1 - 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹ := by
    have hu3 : 27 * t ^ 6 / 262144 ≤ u ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) hu4 3
      nlinarith only [this]
    have h5 : (u ^ 3)⁻¹ ≤ (27 * t ^ 6 / 262144)⁻¹ := inv_anti₀ (by positivity) hu3
    have h6 : (c⁻¹) ^ 2 * (u ^ 3)⁻¹ ≤ (262144 / 27) * t ^ 2 := by
      calc (c⁻¹) ^ 2 * (u ^ 3)⁻¹ ≤ (c⁻¹) ^ 2 * (27 * t ^ 6 / 262144)⁻¹ :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = (262144 / 27) * t ^ 2 := by rw [hci]; field_simp
    have h7 : 5 * π ^ 2 / 96 * ((c⁻¹) ^ 2 * (u ^ 3)⁻¹) ≤ 5 * π ^ 2 / 96 * ((262144 / 27) * t ^ 2) :=
      mul_le_mul_of_nonneg_left h6 (by positivity)
    nlinarith only [h7, hpi10, ht2a, sq_nonneg t]
  have hγ1 : 1 - 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹ ≤ 1 := by
    have : 0 ≤ 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹ := by positivity
    linarith only [this]
  have hτ8 : tau0 u ≤ 1 / 8 := by rw [← hτdef]; linarith only [hτ2, hs160]
  have ht10 : t ≤ 1 / 10 := by nlinarith only [ht2a, ht0]
  have ht100 : t ≤ 1 / 100 := (hM1 c hM1c).trans (min_le_right _ _)
  -- the datum
  have hDdef : hhatIoscD h c u = Real.exp (vTotal StripKernelChoice.ce K4 c α t τ) * uctIoscH u := rfl
  have hD0 : 0 ≤ hhatIoscD h c u := by
    rw [hDdef]
    unfold uctIoscH
    rw [uctHCE_one_add_re]
    have := uctMderiv_pos (tau0_pos hu0)
    unfold uctAlphaOsc
    positivity
  have hℓ0 : 0 < L ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hLpos _
  have hIL : uctIflHhat L = uctAlphaHhat * (L ^ (-(1 / 2 : ℝ)) * Real.exp (-L)) := by unfold uctIflHhat; ring
  have hDI : hhatIoscD h c u ≤ Cd * uctIflHhat L := by
    have hv : Real.exp (vTotal StripKernelChoice.ce K4 c α t τ) ≤ Real.exp Mv := by
      refine Real.exp_le_exp.mpr ?_
      have := (abs_le.mp ((hvbd hc0 ht0 (hM1 c hM1c |>.trans (min_le_left _ _)) hct hαb).2.1 τ)).2
      nlinarith only [this, ht2a, hMv0, sq_nonneg t]
    have hosc := hK0 hu0 hτ8
    have hw := rpow_neg_half_le hLpos hu2
    have hE3 := one_le_three_mul_exp_neg hL1le
    rw [hDdef, hIL, hCd]
    have hex : 0 < Real.exp (vTotal StripKernelChoice.ce K4 c α t τ) := Real.exp_pos _
    have hEp : 0 < Real.exp (-L) := Real.exp_pos _
    calc Real.exp (vTotal StripKernelChoice.ce K4 c α t τ) * uctIoscH u ≤ Real.exp Mv * (K0 * (2 * L ^ (-(1 / 2 : ℝ)))) := by
          refine mul_le_mul hv (hosc.trans (mul_le_mul_of_nonneg_left hw hK00)) ?_ (Real.exp_pos _).le
          have := uctMderiv_pos (tau0_pos hu0)
          unfold uctIoscH; rw [uctHCE_one_add_re]; unfold uctAlphaOsc; positivity
      _ ≤ 6 * Real.exp Mv * K0 / uctAlphaHhat * (uctAlphaHhat * (L ^ (-(1 / 2 : ℝ)) * Real.exp (-L))) := by
          rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hα0.ne']
          have h0 : 0 ≤ Real.exp Mv * K0 := by positivity
          nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE3 hℓ0.le) h0, mul_nonneg h0 hℓ0.le]
  -- the bracket and the assembly
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ16
  have hμbig : 5 ≤ μ := by
    have h1 : 100 ≤ c * t ^ 3 := by
      have hpos : 0 < c * t ^ 3 := by positivity
      have e : (c * t ^ 3) * t = 1 := by rw [← hct]; ring
      nlinarith only [e, ht100, hpos, ht0]
    have h2 : t ^ 3 ≤ 8 * s ^ 3 := by nlinarith only [pow_le_pow_left₀ ht0.le hτs 3]
    have h3 : c * t ^ 3 ≤ 8 * (c * s ^ 3) := by nlinarith only [mul_le_mul_of_nonneg_left h2 hc0.le]
    nlinarith only [hμ16, h1, h3, hpi9, mul_le_mul_of_nonneg_right h3 (sq_nonneg π)]
  set Bk : ℝ := 1 - 5 / (2 * μ ^ 2) +
      Kk * ((s ^ 4 + (1 + K4) * (t ^ 4 + t ^ 6 / s)) / L + (s ^ 2 + t ^ 2 + c⁻¹)) / μ ^ 2 +
      Kk' / μ ^ 4 + Kk'' * (c⁻¹ * s ^ 2 + (c * s)⁻¹) / μ with hBkdef
  have hBk0 : 0 ≤ Bk := by
    have h5 : 5 / (2 * μ ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith only [hμbig]
    have h6 : 0 ≤ Kk * ((s ^ 4 + (1 + K4) * (t ^ 4 + t ^ 6 / s)) / L + (s ^ 2 + t ^ 2 + c⁻¹)) / μ ^ 2 +
      Kk' / μ ^ 4 + Kk'' * (c⁻¹ * s ^ 2 + (c * s)⁻¹) / μ := by
      have : 0 ≤ K4 := by linarith only [hK4]
      positivity
    rw [hBkdef]; linarith only [h5, h6]
  have hQQ : c⁻¹ + (c⁻¹) ^ 2 * (L ^ 2)⁻¹ ≤ c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹ := by
    have e1 : c ^ (-2 : ℝ) = (c⁻¹) ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hc0.le, Real.rpow_natCast, inv_pow]
    have e2 : L ^ (-2 : ℝ) = (L ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hLpos.le, Real.rpow_natCast]
    rw [e1, e2]; linarith
  have hκ : 0 < π * |uctCAi| / 4 * c ^ (-(1 / 2 : ℝ)) := by positivity
  have hre : (hhatWarpC h c L).re = π * |uctCAi| / 4 * c ^ (-(1 / 2 : ℝ)) * (hhatPhaseInt K4 c L1 α L).re := by
    rw [hW hcW, Complex.ofReal_re]
    field_simp
    rfl
  have ht3' : Cr * t ^ 3 ≤ 1 := by
    have h1 : t ≤ 1 / (Cr + 1) := hM6 c hM6c
    have h2 : t ^ 3 ≤ t := pow_le_of_le_one ht0.le ht1 (by norm_num)
    have h3 : Cr * t ≤ 1 := by
      calc Cr * t ≤ Cr * (1 / (Cr + 1)) := mul_le_mul_of_nonneg_left h1 hCr0
        _ ≤ 1 := by
          rw [← div_eq_mul_one_div, div_le_one (by positivity)]; linarith only
    nlinarith only [mul_le_mul_of_nonneg_left h2 hCr0, h3]
  have hCrc : Cr * c⁻¹ ≤ 1 := by
    rw [hcinv]
    have h4 : t ^ 4 ≤ t ^ 3 := pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_left h4 hCr0, ht3']
  have hΔh : |stripDeltaCurv c (fctThetaD (v0 StripKernelChoice.ce K4 t)) τ| ≤ 1 / 2 := by
    refine hΔ.trans ?_
    linarith only [hKt3]
  have hS : π * |uctCAi| / 4 * c ^ (-(1 / 2 : ℝ)) * (s * ‖hhatMacAmp K4 c L1 α s‖ * Real.sqrt (2 * π / μ)) ≤
      (1 + Cr * c⁻¹) * (1 + stripDeltaCurv c (fctThetaD (v0 StripKernelChoice.ce K4 t)) τ) * (c⁻¹ * hhatIoscD h c u) := by
    refine hratioA.trans_eq ?_
    rw [hDdef]; ring
  have hcQ : c⁻¹ ≤ c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹ := by
    have h0 : 0 ≤ c ^ (-2 : ℝ) * L ^ (-2 : ℝ) := by positivity
    linarith only [h0]
  have hfin := hhat_assemble (c := c) (κ := π * |uctCAi| / 4 * c ^ (-(1 / 2 : ℝ)))
    (γ := 1 - 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹) (I := uctIflHhat u) (D := hhatIoscD h c u)
    (IL := uctIflHhat L) (Q := c⁻¹ + (c⁻¹) ^ 2 * (L ^ 2)⁻¹)
    (Q' := c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹)
    (Δ := stripDeltaCurv c (fctThetaD (v0 StripKernelChoice.ce K4 t)) τ) (Cr := Cr) (Cb := Cb) (Cd := Cd) (Cfl := Cfl)
    (X := Real.sqrt π * ((c * u) ^ (-(1 / 2 : ℝ)) * Real.exp (-u)) * (1 - 5 * π ^ 2 / 96 * c * (c * u) ^ (-3 : ℝ)))
    (RJ := (hhatPhaseInt K4 c L1 α L).re) (S := s * ‖hhatMacAmp K4 c L1 α s‖ * Real.sqrt (2 * π / μ)) (B := Bk)
    (E1 := (c * u) ^ (-(1 / 2 : ℝ)) * (c⁻¹ + ((c * u) ^ 2) ⁻¹) + c ^ (-(3 / 2 : ℝ))) (C1 := C1)
    hc0 hκ hγ0 hγ1 hD0 hBk0 hBk hCb0 (by positivity) hQQ hcQ hcore' (hhat_main_term hc0 hu0) hΔh hS hCr0 hCrc
    (hhat_err_term_sharp hc0 hu0 hLpos hL1le hu2 hC10) hDI (by unfold uctIflHhat; positivity) hCd0 hCfl0 (by positivity)
  have eγ : physGamma c (physShift (-1) c) L = 1 - 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹ := by
    unfold physGamma physShift
    change 1 - 5 * π ^ 2 / 96 * c⁻¹ ^ 2 * u ^ (-3 : ℝ) = _
    rw [Real.rpow_neg hu0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsh : L - physShift (-1) c = u := rfl
  rw [hre, eγ, hsh]
  have hP1 : 0 ≤ c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹) := by
    have : 0 ≤ uctIflHhat L := by unfold uctIflHhat; positivity
    positivity
  have hP2 : 0 ≤ c⁻¹ * hhatIoscD h c u * |stripDeltaCurv c (fctThetaD (v0 StripKernelChoice.ce K4 t)) τ| := by
    have : 0 ≤ c⁻¹ := inv_pos.mpr hc0 |>.le
    positivity
  have hC00 : 0 ≤ 3 * Cb * Cd + Cfl + 2 * Cr * Cd := by positivity
  nlinarith only [hfin, hP1, hP2, mul_nonneg hC00 hP1, mul_nonneg hC00 hP2]

/-- info: 'FormalResearch.SignUncertainty.hhatStmtA_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatStmtA_sharp

/-- **Regime A of the `ĥ` macroscopic band in the statement's form** (see the module docstring). -/
theorem hhatStmtA {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK StripKernelChoice.ce K4) :
    ∃ C c₀ sa : ℝ, 0 ≤ C ∧ 2 ≤ c₀ ∧ 0 < sa ∧ sa ≤ 1 / 10 ∧
      ∀ {c L : ℝ}, c₀ ≤ c → 3 / 4 * physDelta c ≤ L →
        L ≤ farRt StripKernelChoice.ce K4 (-1) c (fctWarpAlphaK StripKernelChoice.ce h (-1) c) sa →
        c⁻¹ * physGamma c (physShift (-1) c) L *
            (uctIflHhat (L - physShift (-1) c) - hhatIoscD h c (L - physShift (-1) c)) -
          C * (c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹ * Real.exp L) +
            c⁻¹ * hhatIoscD h c (L - physShift (-1) c) *
              |stripDeltaCurv c (fctThetaD (v0 StripKernelChoice.ce K4 (c ^ (-(1 / 4 : ℝ))))) (tau0 (L - physShift (-1) c))|) ≤
          (hhatWarpC h c L).re := by
  obtain ⟨C, c₀, sa, hC0, hc₀, hsa0, hsa10, H⟩ := hhatStmtA_sharp hK4 h
  refine ⟨C, c₀, sa, hC0, hc₀, hsa0, hsa10, fun {c L} hc h34 hLs => ?_⟩
  have hc0 : 0 < c := by linarith only [hc₀, hc]
  have hδ : 0 < physDelta c := uctM_pos (Real.rpow_pos_of_pos hc0 _)
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) h34
  have h1 := H hc h34 hLs
  have hexp : 1 ≤ Real.exp L := Real.one_le_exp hLpos.le
  have hI0 : 0 ≤ c⁻¹ * uctIflHhat L := by have := uctAlphaHhat_pos; unfold uctIflHhat; positivity
  have hQ : c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹ ≤ c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹ * Real.exp L := by
    nlinarith only [hexp, inv_pos.mpr hc0]
  have hM : c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹) ≤
      c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹ * Real.exp L) :=
    mul_le_mul_of_nonneg_left hQ hI0
  nlinarith only [h1, hM, hC0]

/-- info: 'FormalResearch.SignUncertainty.hhatStmtA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatStmtA

end FormalResearch.SignUncertainty
