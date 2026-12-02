module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Skeleton
public import FormalResearch.ModularBootstrap.Upper.Ramped.RampedRegionOneAiry
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Prelim
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Quantile

/-! # A5 defect, window range: `M s |a_{N+1}| ≤ τ₁` for small `ν₀`

With `s = λ/κ = 1/(β c^{2/3})` and `N = N_split = ⌊ν₀ c⌋`: `|a_{N+1}| ≤ 3 (N+1)^{2/3} ≤ 6 ν₀^{2/3} c^{2/3}` (for `ν₀ c ≥ 1`), so
`M s · 3 (N+1)^{2/3} ≤ 6 M ν₀^{2/3}/β ≤ τ₁` once `ν₀ ≤ ν₁(M, τ₁)`.  This is the window-range input of `UpperA5FPQFinal.Q_defect`.
Class: proved. -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRange

open UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

theorem lam_div_kappa {c : ℝ} (hc : 0 < c) : lam c / kappaComb = (betaTip * c ^ (2 / 3 : ℝ))⁻¹ := by
  rw [betaTip_mul_rpow hc, inv_div]

theorem window_range (M τ1 : ℝ) (hM : 1 ≤ M) (hτ1 : 0 < τ1) :
    ∃ ν1 : ℝ, 0 < ν1 ∧ ∀ (P : CutoffParams) {c : ℝ}, 0 < c → 1 ≤ P.ν0 * c → P.ν0 ≤ ν1 →
      M * (lam c / kappaComb) * (3 * ((Nsplit P c : ℝ) + 1) ^ (2 / 3 : ℝ)) ≤ τ1 := by
  have hβ := betaTip_pos
  refine ⟨(τ1 * betaTip / (6 * M)) ^ (3 / 2 : ℝ), by positivity, fun P c hc h1 hν => ?_⟩
  have hν0 := P.ν0_pos
  have hN : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hN1 : (Nsplit P c : ℝ) + 1 ≤ 2 * (P.ν0 * c) := by linarith
  have hp : ((Nsplit P c : ℝ) + 1) ^ (2 / 3 : ℝ) ≤ (2 * (P.ν0 * c)) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hN1 (by norm_num)
  have h2 : (2 * (P.ν0 * c)) ^ (2 / 3 : ℝ) ≤ 2 * (P.ν0 ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow hν0.le hc.le]
    have : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := by norm_num
    have hpos : 0 ≤ P.ν0 ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ) := by positivity
    nlinarith only [this, hpos]
  have hcp : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc _
  have hν23 : P.ν0 ^ (2 / 3 : ℝ) ≤ τ1 * betaTip / (6 * M) := by
    have := Real.rpow_le_rpow hν0.le hν (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rwa [← Real.rpow_mul (by positivity), show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one] at this
  rw [lam_div_kappa hc]
  have hM0 : 0 < M := by linarith
  calc M * (betaTip * c ^ (2 / 3 : ℝ))⁻¹ * (3 * ((Nsplit P c : ℝ) + 1) ^ (2 / 3 : ℝ)) ≤
      M * (betaTip * c ^ (2 / 3 : ℝ))⁻¹ * (3 * (2 * (P.ν0 ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith only [hp, h2]
    _ = 6 * M * P.ν0 ^ (2 / 3 : ℝ) / betaTip := by field_simp; norm_num
    _ ≤ τ1 := by
        rw [div_le_iff₀ hβ]
        have := mul_le_mul_of_nonneg_left hν23 (by positivity : (0 : ℝ) ≤ 6 * M)
        have e : 6 * M * (τ1 * betaTip / (6 * M)) = τ1 * betaTip := by field_simp
        nlinarith only [this, e]

/-- `|a_{N+1}| ≤ 3 (N+1)^{2/3}`. -/
theorem airy_abs_le (N : ℕ) : |airyZero (N + 1)| ≤ 3 * ((N : ℝ) + 1) ^ (2 / 3 : ℝ) := by
  have := airyZero_abs_le_pow (n := N + 1) (by omega)
  simpa using this

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRange.window_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_range

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRange.airy_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_abs_le

theorem nsplit_le {P : CutoffParams} {c : ℝ} (hc : 0 < c) (h1 : 1 ≤ P.ν0 * c) :
    3 * ((Nsplit P c : ℝ) + 1) ^ (2 / 3 : ℝ) ≤ 6 * c ^ (2 / 3 : ℝ) := by
  have hν0 := P.ν0_pos
  have hν1 := P.ν0_lt_one
  have hN : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hN1 : (Nsplit P c : ℝ) + 1 ≤ 2 * c := by nlinarith only [hN, h1, hν1, hc]
  have hp : ((Nsplit P c : ℝ) + 1) ^ (2 / 3 : ℝ) ≤ (2 * c) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hN1 (by norm_num)
  have h2 : (2 * c) ^ (2 / 3 : ℝ) ≤ 2 * c ^ (2 / 3 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hc.le]
    have : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := by norm_num
    nlinarith only [this, Real.rpow_nonneg hc.le (2 / 3 : ℝ)]
  linarith only [hp, h2]

/-- `δ · (window top) → 0`: `δ · 3 (N+1)^{2/3} ≤ τ` for large `c` (uses `δ = K_δ c^{-1} log c`). -/
theorem delta_W_small (P : CutoffParams) {τ : ℝ} (hτ : 0 < τ) :
    ∃ c0 : ℝ, 1 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → 1 ≤ P.ν0 * c →
      delta P c * (3 * ((Nsplit P c : ℝ) + 1) ^ (2 / 3 : ℝ)) ≤ τ := by
  have hK := P.Kδ_pos
  refine ⟨max 1 (36 * P.Kδ / τ) ^ 6, ?_, fun c hc h1 => ?_⟩
  · calc (1 : ℝ) = 1 ^ 6 := by norm_num
      _ ≤ max 1 (36 * P.Kδ / τ) ^ 6 := pow_le_pow_left₀ zero_le_one (le_max_left _ _) 6
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ max 1 (36 * P.Kδ / τ) ^ 6 := by
      calc (1 : ℝ) = 1 ^ 6 := by norm_num
        _ ≤ max 1 (36 * P.Kδ / τ) ^ 6 := pow_le_pow_left₀ zero_le_one (le_max_left _ _) 6
    linarith
  have hc0 : 0 < c := by linarith
  have hN := nsplit_le hc0 h1
  have hlog : Real.log c ≤ c ^ (1 / 6 : ℝ) / (1 / 6) := Real.log_le_rpow_div hc0.le (by norm_num)
  have hq : 36 * P.Kδ / τ ≤ c ^ (1 / 6 : ℝ) := by
    have h0 : 0 ≤ max 1 (36 * P.Kδ / τ) := le_trans zero_le_one (le_max_left _ _)
    have := Real.rpow_le_rpow (pow_nonneg h0 6) hc (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0, show ((6 : ℕ) : ℝ) * (1 / 6) = 1 by norm_num,
      Real.rpow_one] at this
    exact (le_max_right _ _).trans this
  have hcp6 : 0 < c ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hcm : c ^ (-1 : ℝ) * c ^ (2 / 3 : ℝ) = c ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_add hc0]; norm_num
  have hcm2 : c ^ (-(1 / 3) : ℝ) * c ^ (1 / 6 : ℝ) = c ^ (-(1 / 6) : ℝ) := by
    rw [← Real.rpow_add hc0]; norm_num
  have hcm3 : c ^ (-(1 / 6) : ℝ) * c ^ (1 / 6 : ℝ) = 1 := by
    rw [← Real.rpow_add hc0]; norm_num
  have hlog0 : 0 ≤ Real.log c := Real.log_nonneg hc1
  unfold delta
  have hpos : 0 ≤ c ^ (-1 : ℝ) := Real.rpow_nonneg hc0.le _
  calc P.Kδ * c ^ (-1 : ℝ) * Real.log c * (3 * ((Nsplit P c : ℝ) + 1) ^ (2 / 3 : ℝ)) ≤
      P.Kδ * c ^ (-1 : ℝ) * Real.log c * (6 * c ^ (2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hN (by positivity)
    _ = 6 * P.Kδ * (c ^ (-1 : ℝ) * c ^ (2 / 3 : ℝ)) * Real.log c := by ring
    _ ≤ 6 * P.Kδ * c ^ (-(1 / 3) : ℝ) * (c ^ (1 / 6 : ℝ) / (1 / 6)) := by
        rw [hcm]
        have : 0 ≤ 6 * P.Kδ * c ^ (-(1 / 3) : ℝ) := by positivity
        calc 6 * P.Kδ * c ^ (-(1 / 3) : ℝ) * Real.log c ≤ 6 * P.Kδ * c ^ (-(1 / 3) : ℝ) * (c ^ (1 / 6 : ℝ) / (1 / 6)) :=
              mul_le_mul_of_nonneg_left hlog this
          _ = _ := by ring
    _ = 36 * P.Kδ * c ^ (-(1 / 6) : ℝ) := by
        have : 6 * P.Kδ * c ^ (-(1 / 3) : ℝ) * (c ^ (1 / 6 : ℝ) / (1 / 6)) =
            36 * P.Kδ * (c ^ (-(1 / 3) : ℝ) * c ^ (1 / 6 : ℝ)) := by ring
        rw [this, hcm2]
    _ ≤ τ := by
        have hq' : 36 * P.Kδ ≤ τ * c ^ (1 / 6 : ℝ) := by
          rw [div_le_iff₀ hτ] at hq; linarith only [hq]
        have := mul_le_mul_of_nonneg_right hq' (Real.rpow_nonneg hc0.le (-(1 / 6) : ℝ))
        have e : τ * c ^ (1 / 6 : ℝ) * c ^ (-(1 / 6) : ℝ) = τ := by
          rw [mul_assoc, mul_comm (c ^ (1 / 6 : ℝ)), hcm3, mul_one]
        linarith only [this, e]

/-- For large `c`: `0 < δ ≤ 1/4`, and `L · max(λ/κ, δ) ≤ 1/2`. -/
theorem scale_small (P : CutoffParams) {L : ℝ} (hL : 1 ≤ L) :
    ∃ c0 : ℝ, 1 < c0 ∧ ∀ c : ℝ, c0 ≤ c → 0 < delta P c ∧ delta P c ≤ 1 / 4 ∧
      L * max (lam c / kappaComb) (delta P c) ≤ 1 / 2 := by
  have hK := P.Kδ_pos
  have hβ := betaTip_pos
  set C : ℝ := max (1 / betaTip) (3 * P.Kδ) with hC
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set ε : ℝ := min (1 / (2 * L)) (1 / 4) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
  refine ⟨max 2 ((C / ε) ^ (3 / 2 : ℝ)), lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun c hc => ?_⟩
  have hc2 : 2 ≤ c := (le_max_left _ _).trans hc
  have hc1 : 1 < c := by linarith
  have hc0 : 0 < c := by linarith
  have hcε : (C / ε) ^ (3 / 2 : ℝ) ≤ c := (le_max_right _ _).trans hc
  have hcp : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hbig : C / ε ≤ c ^ (2 / 3 : ℝ) := by
    have := Real.rpow_le_rpow (by positivity) hcε (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rwa [← Real.rpow_mul (by positivity), show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one] at this
  have hCε : C ≤ ε * c ^ (2 / 3 : ℝ) := by rw [div_le_iff₀ hε0] at hbig; linarith only [hbig]
  have hs : lam c / kappaComb ≤ ε := by
    rw [lam_div_kappa hc0, inv_le_comm₀ (by positivity) hε0]
    have h1 : 1 / betaTip ≤ C := le_max_left _ _
    have : 1 / ε ≤ betaTip * c ^ (2 / 3 : ℝ) := by
      rw [div_le_iff₀ hε0]
      have := mul_le_mul_of_nonneg_left (h1.trans hCε) hβ.le
      have e : betaTip * (1 / betaTip) = 1 := by field_simp
      nlinarith only [this, e, mul_le_mul_of_nonneg_left h1 hβ.le]
    simpa using this
  have hd : delta P c ≤ ε := by
    have h1 := delta_le_rpow P hc1.le
    have h2 : 3 * P.Kδ ≤ C := le_max_right _ _
    have h3 : c ^ (-(2 / 3) : ℝ) * c ^ (2 / 3 : ℝ) = 1 := by rw [← Real.rpow_add hc0]; norm_num
    have hneg : 0 < c ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hc0 _
    calc delta P c ≤ 3 * P.Kδ * c ^ (-(2 / 3) : ℝ) := h1
      _ ≤ (ε * c ^ (2 / 3 : ℝ)) * c ^ (-(2 / 3) : ℝ) :=
          mul_le_mul_of_nonneg_right (h2.trans hCε) hneg.le
      _ = ε := by rw [mul_assoc, mul_comm (c ^ (2 / 3 : ℝ)), h3, mul_one]
  have hmax : max (lam c / kappaComb) (delta P c) ≤ ε := max_le hs hd
  refine ⟨UpperE1.delta_pos P hc1, hd.trans (min_le_right _ _), ?_⟩
  have hLε : L * ε ≤ 1 / 2 := by
    have : ε ≤ 1 / (2 * L) := min_le_left _ _
    calc L * ε ≤ L * (1 / (2 * L)) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = 1 / 2 := by field_simp
  exact (mul_le_mul_of_nonneg_left hmax (by linarith)).trans hLε

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRange.delta_W_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms delta_W_small

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRange.scale_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scale_small

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRange.nsplit_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nsplit_le

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRange
