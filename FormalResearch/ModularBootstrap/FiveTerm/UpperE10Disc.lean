module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Xsplit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Quantile
public import FormalResearch.ModularBootstrap.Upper.Ramped.RampedRegionOneAiry

/-!
# FIVE-U `E10`, clause (1): the disc `|u| < κ τ_0/(2λ)` (C14 proof, step (a))

Clause (1) of `E10` (`UpperEstimatesA5.lean`, section 3) for `R' = κ τ_0/(2λ)`:
* `|a_{N_split+1}| < R'`, and
* `|κ σ̂(x)| < R'` for `ξ_* - r_* ≤ x ≤ x_split`.

Proved here, uniformly in `P_0` with `ν_0 ≤ ν_max`:
* the Airy part from `|a_n|³ ≤ 27 n²`, `N_split + 1 ≤ 2 ν_0 c` (for `ν_0 c ≥ 1`) and `λ³ = 1/(k_tip c)²`;
* the window part from the uniform tip-window bound `TipWindowBound` (an explicit hypothesis, see below), together with
  `x_split < ξ_* + r` (`UpperE1.xsplit_lt`, which needs `ν_0 ≤ r²/24`).

**Input not proved here.** `TipWindowBound` is a bound on `τ̂` on `[ξ_* - ρ, x_split]` with constants uniform in `P_0`
(`ν_0 ≤ k_tip/10`). The existing lemmas (`tauHat_lip`, `tauHat_deriv_quarter`, `sigmaHat_strictMonoOn`, ...) give windows
depending on the fixed `P`, whereas the shell needs `r_0` before `P_0`; the uniform version is not in the repository.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE10Disc

open FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

/-- **Input (uniform tip-window bound; not proved here).** There are `C_w, ρ > 0` such that for every `P_0` with
`ν_0 ≤ k_tip/10` there is `c_1` with `|τ̂(x)| ≤ C_w (ν_0^{2/3} + |x - ξ_*|)` for all `c ≥ c_1` and all
`x ∈ [ξ_* - ρ, x_split]`. -/
def TipWindowBound : Prop :=
  ∃ Cw ρ : ℝ, 0 < Cw ∧ 0 < ρ ∧ ∀ P0 : CutoffParams, P0.ν0 ≤ kTip / 10 → ∃ c1 : ℝ, ∀ c : ℝ, c1 ≤ c →
    ∀ x : ℝ, xiStar - ρ ≤ x → x ≤ xsplit P0 c →
      |tauHat P0 c x| ≤ Cw * (P0.ν0 ^ (2 / 3 : ℝ) + |x - xiStar|)

/-- **`E10` clause (1)**, in the `UniformEst` shape: `τ_0` first, then `r_0, ν_max`, then `c_1` after `P_0` and
uniform in `r_s`. -/
theorem e10_disc (hTip : TipWindowBound) (τ0 : ℝ) (hτ0 : 0 < τ0) :
    ∃ r0 νmax : ℝ, 0 < r0 ∧ 0 < νmax ∧ ∀ P0 : CutoffParams, P0.ν0 ≤ νmax → ∃ c1 : ℝ, ∀ c : ℝ, c1 ≤ c →
      ∀ rs : ℝ, 0 < rs → rs ≤ r0 →
        |airyZero (Nsplit P0 c + 1)| < kappaComb * τ0 / (2 * lam c) ∧
        ∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplit P0 c →
          |kappaComb * sigmaHat P0 c x| < kappaComb * τ0 / (2 * lam c) := by
  obtain ⟨Cw, ρ, hCw, hρ, hT⟩ := hTip
  have hk : 0 < kTip := kTip_pos
  have hκ : 0 < kappaComb := kappaComb_pos
  have hr : 0 < τ0 / (8 * Cw) := by positivity
  have hCwr : Cw * (τ0 / (8 * Cw) + τ0 / (8 * Cw)) = τ0 / 4 := by field_simp; ring
  have hB : 0 < kappaComb * τ0 / 2 := by positivity
  have hq : 0 < min 1 ((kappaComb * τ0 / 2) ^ 3) := lt_min one_pos (by positivity)
  have hq1 : min 1 ((kappaComb * τ0 / 2) ^ 3) ≤ 1 := min_le_left _ _
  have hqB : min 1 ((kappaComb * τ0 / 2) ^ 3) ≤ (kappaComb * τ0 / 2) ^ 3 := min_le_right _ _
  set r : ℝ := τ0 / (8 * Cw) with hr_def
  set B : ℝ := kappaComb * τ0 / 2 with hB_def
  set q : ℝ := min 1 (B ^ 3) with hq_def
  have hr32 : 0 < r ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hr _
  refine ⟨min ρ r, min (kTip / 10) (min (r ^ 2 / 24) (min (kTip * q / 11) (r ^ (3 / 2 : ℝ)))),
    lt_min hρ hr, lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) hr32)), ?_⟩
  intro P0 hP0
  have hν1 : P0.ν0 ≤ kTip / 10 := hP0.trans (min_le_left _ _)
  have hν2 : P0.ν0 ≤ r ^ 2 / 24 := hP0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hν3 : P0.ν0 ≤ kTip * q / 11 :=
    hP0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hν4 : P0.ν0 ≤ r ^ (3 / 2 : ℝ) :=
    hP0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hν0 : 0 < P0.ν0 := P0.ν0_pos
  -- `ν_0^{2/3} ≤ r`
  have hνr : P0.ν0 ^ (2 / 3 : ℝ) ≤ r := by
    calc P0.ν0 ^ (2 / 3 : ℝ) ≤ (r ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow hν0.le hν4 (by norm_num)
      _ = r := by rw [← Real.rpow_mul hr.le]; norm_num
  obtain ⟨c1X, -, hX⟩ := UpperE1.xsplit_lt P0 hν1 hr hν2
  obtain ⟨c1T, hT1⟩ := hT P0 hν1
  refine ⟨max (max c1X c1T) (max 1 (1 / P0.ν0)), fun c hc => ?_⟩
  have hcX : c1X ≤ c := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hc)
  have hcT : c1T ≤ c := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hc)
  have hcA : max 1 (1 / P0.ν0) ≤ c := le_trans (le_max_right _ _) hc
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hcA
  have hc0 : 0 < c := by linarith
  have hνc : 1 ≤ P0.ν0 * c := by
    have h1 : 1 / P0.ν0 ≤ c := (le_max_right _ _).trans hcA
    rw [div_le_iff₀ hν0] at h1
    linarith [mul_comm c P0.ν0]
  have hl : 0 < lam c := by
    unfold lam lambdaComb; have := hk; positivity
  intro rs hrs hrsr
  refine ⟨?_, ?_⟩
  · -- Airy part: `λ |a_{N+1}| < B`
    have hNle : ((Nsplit P0 c : ℕ) : ℝ) ≤ P0.ν0 * c := Nat.floor_le (by positivity)
    have hNlt : P0.ν0 * c < ((Nsplit P0 c : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one (P0.ν0 * c)
    have hn1 : 1 ≤ Nsplit P0 c + 1 := by omega
    have h1 := Upper.Ramped.airyZero_abs_le_pow hn1
    have hnc : ((Nsplit P0 c + 1 : ℕ) : ℝ) ≤ 2 * (P0.ν0 * c) := by
      push_cast; linarith
    have h0 : 0 ≤ |airyZero (Nsplit P0 c + 1)| := abs_nonneg _
    have hcube1 : |airyZero (Nsplit P0 c + 1)| ^ 3 ≤ (3 * ((Nsplit P0 c + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ h0 h1 3
    have hpow : (((Nsplit P0 c + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = ((Nsplit P0 c + 1 : ℕ) : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    have hcube2 : |airyZero (Nsplit P0 c + 1)| ^ 3 ≤ 27 * (2 * (P0.ν0 * c)) ^ 2 := by
      have hsq : ((Nsplit P0 c + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * (P0.ν0 * c)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hnc 2
      calc |airyZero (Nsplit P0 c + 1)| ^ 3 ≤ (3 * ((Nsplit P0 c + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := hcube1
        _ = 27 * (((Nsplit P0 c + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by ring
        _ = 27 * ((Nsplit P0 c + 1 : ℕ) : ℝ) ^ 2 := by rw [hpow]
        _ ≤ 27 * (2 * (P0.ν0 * c)) ^ 2 := by linarith
    have hcubeL : lam c ^ 3 = 1 / (kTip * c) ^ 2 := UpperE1.lambdaComb_cube hc0
    have hcomp : (lam c * |airyZero (Nsplit P0 c + 1)|) ^ 3 < B ^ 3 := by
      have hkey : 108 * P0.ν0 ^ 2 / kTip ^ 2 ≤ 108 * q ^ 2 / 121 := by
        have hsq : P0.ν0 ^ 2 ≤ (kTip * q / 11) ^ 2 := pow_le_pow_left₀ hν0.le hν3 2
        have hexp : (kTip * q / 11) ^ 2 = kTip ^ 2 * q ^ 2 / 121 := by ring
        rw [div_le_iff₀ (by positivity)]
        linarith [hsq, hexp]
      have hqsq : q ^ 2 ≤ q := by
        have : q ^ 2 = q * q := by ring
        have hq1' : q * q ≤ q * 1 := mul_le_mul_of_nonneg_left hq1 hq.le
        linarith
      have hq2 : 108 * q ^ 2 / 121 < q := by linarith
      have hval : lam c ^ 3 * (27 * (2 * (P0.ν0 * c)) ^ 2) = 108 * P0.ν0 ^ 2 / kTip ^ 2 := by
        rw [hcubeL]; field_simp; ring
      calc (lam c * |airyZero (Nsplit P0 c + 1)|) ^ 3
          = lam c ^ 3 * |airyZero (Nsplit P0 c + 1)| ^ 3 := by ring
        _ ≤ lam c ^ 3 * (27 * (2 * (P0.ν0 * c)) ^ 2) :=
            mul_le_mul_of_nonneg_left hcube2 (by positivity)
        _ = 108 * P0.ν0 ^ 2 / kTip ^ 2 := hval
        _ ≤ 108 * q ^ 2 / 121 := hkey
        _ < q := hq2
        _ ≤ B ^ 3 := hqB
    have hlB : lam c * |airyZero (Nsplit P0 c + 1)| < B :=
      lt_of_pow_lt_pow_left₀ 3 hB.le hcomp
    rw [lt_div_iff₀ (by positivity)]
    have hκτ : kappaComb * τ0 = 2 * B := by rw [hB_def]; ring
    have e : |airyZero (Nsplit P0 c + 1)| * (2 * lam c) = 2 * (lam c * |airyZero (Nsplit P0 c + 1)|) := by ring
    rw [e, hκτ]
    linarith [hlB]
  · -- window part: `|κ σ̂(x)| < R'`
    intro x hx1 hx2
    have hxr : |x - xiStar| ≤ r := by
      rcases le_total xiStar x with h | h
      · rw [abs_of_nonneg (by linarith)]
        have := hX c hcX
        linarith
      · rw [abs_of_nonpos (by linarith)]
        have := min_le_right ρ r
        linarith
    have hxρ : xiStar - ρ ≤ x := by
      have := min_le_left ρ r
      linarith
    have hτ : |tauHat P0 c x| ≤ τ0 / 4 := by
      calc |tauHat P0 c x| ≤ Cw * (P0.ν0 ^ (2 / 3 : ℝ) + |x - xiStar|) := hT1 c hcT x hxρ hx2
        _ ≤ Cw * (r + r) := mul_le_mul_of_nonneg_left (add_le_add hνr hxr) hCw.le
        _ = τ0 / 4 := hCwr
    have hsig : |kappaComb * sigmaHat P0 c x| = kappaComb * |tauHat P0 c x| / lam c := by
      unfold sigmaHat
      rw [abs_mul, abs_div, abs_of_pos hκ, abs_of_pos hl]
      ring
    rw [hsig, div_lt_div_iff₀ hl (by positivity)]
    have h1 : kappaComb * |tauHat P0 c x| ≤ kappaComb * (τ0 / 4) := mul_le_mul_of_nonneg_left hτ hκ.le
    have h2 : kappaComb * |tauHat P0 c x| * (2 * lam c) ≤ kappaComb * (τ0 / 4) * (2 * lam c) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : 0 < kappaComb * τ0 * lam c := by positivity
    linarith [h2, h3]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10Disc.e10_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e10_disc

end FormalResearch.ModularBootstrap.FiveTerm.UpperE10Disc
