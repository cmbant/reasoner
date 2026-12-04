module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5WidthAlg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5HiClose
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1TaperDeriv
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Weight

/-!
# FIVE-U package E8, part 71: the global width weight of the comb (step C5.2 headline)

`width_weight`: for `ν_0` small, `K_δ ≥ K_min(ν_0)`, `C_I ≥ 2C_buf + 8` and `c` large (after `P`) there are a global `ScaleHyp` function `t`
(`t k = -u_k`) and a global `WeightHyp` function `w` (the SAME constant `C_0`, depending on `P_0` only) such that for every integer
`n_0 < k ≤ 2N_split`, `2a_0 ≤ k`: `|w(k) - ε_{k,u}²| ≤ C_θ c⁻¹ log c · t'(k)²` (`C_θ` depends on `P`).  The weight is the interpolation
`w = exp((1-ψ) log w_mid + ψ log w_sharp)` with `w_mid = ε_u²` exactly on `(n_0, N]` (`width_weight_mid`), `w_sharp = (t'/χ̃')²(η♯ (χ^sh)')²`
(`weightHyp_wSharp`), `ψ = 1 - θ_cut(2a/N)` (`logReg_interp`); the closeness at the integer sites is `mid_close` on `(N/2, N]` and
`high_close` on `(N, 2N]`.  Class: proved.  (`C_θ` genuinely depends on `C_I - C_buf`: the true heights jump by `~(C_I - C_buf) c⁻¹ log c`
relatively at `k = N_split`.)
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign UpperE1 UpperE6 OuterStrip FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Comb

/-- `(χ^sh)' ≤ 2 χ̃'` on `[ν_0 c/4, 2N]` over `D : OuterTipDatum`. -/
lemma xj1Of_le_two_mul (D : OuterStrip.OuterTipDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, P0.ν0 * c / 4 ≤ a → a ≤ 2 * (Nsplit P0 c : ℝ) →
      0 < xj1Of D.toOuterStripDatum P0 c a ∧ xj1Of D.toOuterStripDatum P0 c a ≤ 2 * deriv (chiTildeOf D P0 c) a := by
  obtain ⟨Cd, hCd, c1d, hc1d, hd⟩ := taper_derivOf D P0 hν
  obtain ⟨c1j, hc1j, hj⟩ := chiShOf_jet D.toOuterStripDatum P0
  obtain ⟨Ks, hKs, c1x, hc1x, hxs⟩ := chiShOf_sizes D.toOuterStripDatum P0
  have hν0 := P0.ν0_pos
  refine ⟨max (max (max c1d c1j) (max c1x (4 / P0.ν0))) (max (16 * Cd / P0.ν0 + 1) (2 / P0.ν0)), le_trans hc1d
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))), fun c hc a ha ha2 => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcd, hcj⟩, hcx, hc4⟩, hc16, hcN⟩ := hc
  have hc0 : 0 < c := by
    have : 0 < 4 / P0.ν0 := by positivity
    linarith
  have ha1 : 1 ≤ a := by
    have : 4 ≤ P0.ν0 * c := by rw [div_le_iff₀ hν0] at hc4; linarith
    linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨-, hr, -⟩ := hd c hcd a ha1 ha2
  have hxj : deriv (chiShOf D.toOuterStripDatum P0 c) a = xj1Of D.toOuterStripDatum P0 c a := (hj c hcj a (by linarith)).1.deriv
  have hxpos : 0 < xj1Of D.toOuterStripDatum P0 c a := by
    obtain ⟨-, -, -, -, -, h6, -⟩ := hxs c hcx a ha1 (by
      have h1 : (Nsplit P0 c : ℝ) ≤ P0.ν0 * c := Nat.floor_le (by positivity)
      nlinarith only [ha2, h1, hν, hc0, kTip_pos])
    exact h6
  rw [hxj] at hr
  have h1 : a ^ (-2 : ℝ) ≤ a ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
  have h2 : a ^ (-(4 / 3) : ℝ) ≤ a ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
  have h3 : c ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hp : 0 < a ^ (-1 : ℝ) := Real.rpow_pos_of_pos ha0 _
  have h4 : a ^ (-1 : ℝ) ≤ 4 / (P0.ν0 * c) := by
    rw [Real.rpow_neg_one, ← one_div, div_le_div_iff₀ ha0 (by positivity)]
    nlinarith only [ha, hν0, hc0]
  have h5 : c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ) ≤ a ^ (-1 : ℝ) := by
    calc c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ) ≤ 1 * a ^ (-1 : ℝ) :=
          mul_le_mul h3 h2 (Real.rpow_nonneg ha0.le _) zero_le_one
      _ = a ^ (-1 : ℝ) := one_mul _
  have h6 : Cd * (a ^ (-2 : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ)) ≤ 1 / 2 := by
    have : a ^ (-2 : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ) ≤ 8 / (P0.ν0 * c) := by
      have : 8 / (P0.ν0 * c) = 4 / (P0.ν0 * c) + 4 / (P0.ν0 * c) := by ring
      linarith only [h1, h4, h5, this]
    calc Cd * (a ^ (-2 : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ)) ≤ Cd * (8 / (P0.ν0 * c)) :=
          mul_le_mul_of_nonneg_left this hCd.le
      _ ≤ 1 / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        have : 16 * Cd / P0.ν0 + 1 ≤ c := hc16
        rw [div_add_one hν0.ne', div_le_iff₀ hν0] at this
        nlinarith only [this, hCd, hν0]
  have h7 := (abs_le.mp (hr.trans h6)).1
  have h8 : 1 / 2 ≤ deriv (chiTildeOf D P0 c) a / xj1Of D.toOuterStripDatum P0 c a := by linarith only [h7]
  rw [le_div_iff₀ hxpos] at h8
  exact ⟨hxpos, by linarith only [h8]⟩

/-- `(χ^sh)' ≤ 2 χ̃'` on `[ν_0 c/4, 2N]`. -/
lemma xj1_le_two_mul (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, P0.ν0 * c / 4 ≤ a → a ≤ 2 * (Nsplit P0 c : ℝ) → 0 < xj1 P0 c a ∧ xj1 P0 c a ≤ 2 * deriv (chiTilde P0 c) a := by
  obtain ⟨Cd, hCd, c1d, hc1d, hd⟩ := taper_deriv P0 hν
  obtain ⟨c1j, hc1j, hj⟩ := chiSh_jet P0
  obtain ⟨Ks, hKs, c1x, hc1x, hxs⟩ := chiSh_sizes P0
  have hν0 := P0.ν0_pos
  refine ⟨max (max (max c1d c1j) (max c1x (4 / P0.ν0))) (max (16 * Cd / P0.ν0 + 1) (2 / P0.ν0)), le_trans hc1d
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))), fun c hc a ha ha2 => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcd, hcj⟩, hcx, hc4⟩, hc16, hcN⟩ := hc
  have hc0 : 0 < c := by
    have : 0 < 4 / P0.ν0 := by positivity
    linarith
  have ha1 : 1 ≤ a := by
    have : 4 ≤ P0.ν0 * c := by rw [div_le_iff₀ hν0] at hc4; linarith
    linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨-, hr, -⟩ := hd c hcd a ha1 ha2
  have hxj : deriv (chiSh P0 c) a = xj1 P0 c a := (hj c hcj a (by linarith)).1.deriv
  have hxpos : 0 < xj1 P0 c a := by
    obtain ⟨-, -, -, -, -, h6, -⟩ := hxs c hcx a ha1 (by
      have h1 : (Nsplit P0 c : ℝ) ≤ P0.ν0 * c := Nat.floor_le (by positivity)
      nlinarith only [ha2, h1, hν, hc0, kTip_pos])
    exact h6
  rw [hxj] at hr
  have h1 : a ^ (-2 : ℝ) ≤ a ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
  have h2 : a ^ (-(4 / 3) : ℝ) ≤ a ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
  have h3 : c ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hp : 0 < a ^ (-1 : ℝ) := Real.rpow_pos_of_pos ha0 _
  have h4 : a ^ (-1 : ℝ) ≤ 4 / (P0.ν0 * c) := by
    rw [Real.rpow_neg_one, ← one_div, div_le_div_iff₀ ha0 (by positivity)]
    nlinarith only [ha, hν0, hc0]
  have h5 : c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ) ≤ a ^ (-1 : ℝ) := by
    calc c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ) ≤ 1 * a ^ (-1 : ℝ) :=
          mul_le_mul h3 h2 (Real.rpow_nonneg ha0.le _) zero_le_one
      _ = a ^ (-1 : ℝ) := one_mul _
  have h6 : Cd * (a ^ (-2 : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ)) ≤ 1 / 2 := by
    have : a ^ (-2 : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ) ≤ 8 / (P0.ν0 * c) := by
      have : 8 / (P0.ν0 * c) = 4 / (P0.ν0 * c) + 4 / (P0.ν0 * c) := by ring
      linarith only [h1, h4, h5, this]
    calc Cd * (a ^ (-2 : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ)) ≤ Cd * (8 / (P0.ν0 * c)) :=
          mul_le_mul_of_nonneg_left this hCd.le
      _ ≤ 1 / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        have : 16 * Cd / P0.ν0 + 1 ≤ c := hc16
        rw [div_add_one hν0.ne', div_le_iff₀ hν0] at this
        nlinarith only [this, hCd, hν0]
  have h7 := (abs_le.mp (hr.trans h6)).1
  have h8 : 1 / 2 ≤ deriv (chiTilde P0 c) a / xj1 P0 c a := by linarith only [h7]
  rw [le_div_iff₀ hxpos] at h8
  exact ⟨hxpos, by linarith only [h8]⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.xj1_le_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xj1_le_two_mul

theorem width_weightOf (D : OuterStrip.UpperDatum) :
    ∃ a0 : ℝ, 1 ≤ a0 ∧ ∃ νs : ℝ, 0 < νs ∧ ∃ Km : ℝ → ℝ, ∀ P0 : CutoffParams, P0.ν0 ≤ νs →
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ P : UpperParams, P.toCutoffParams = P0 → Km P0.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI →
      ∃ Cθ c1 : ℝ, 0 ≤ Cθ ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
        ∃ t t1 t2 t3 : ℝ → ℝ, ScaleHyp t t1 t2 t3 C0 ∧
          (∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P0 c : ℝ) →
            t a = kappaComb * sigmaHatOf D.toOuterTipDatum P0 c (chiTildeOf D.toOuterTipDatum P0 c a)) ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P0 c → t k = -uSiteOf D.toOuterTipDatum P0 c k) ∧
          ∃ w w1 w2 : ℝ → ℝ, WeightHyp w w1 w2 C0 ∧
            ∀ k : ℕ, P.n0 < k → 2 * a0 ≤ (k : ℝ) → k ≤ 2 * Nsplit P0 c →
              |w (k : ℝ) - epsUOf D P c k ^ 2| ≤ Cθ * (c ^ (-1 : ℝ) * Real.log c) * t1 (k : ℝ) ^ 2 := by
  obtain ⟨a0, ha0, νm, hνm, hmid⟩ := width_weight_midOf D
  obtain ⟨νc, hνc, Kmc, hmc⟩ := mid_closeOf D
  obtain ⟨B, hB, hint⟩ := logReg_interp
  have hkt := kTip_pos
  refine ⟨a0, ha0, min (min νm νc) (kTip / 10), lt_min (lt_min hνm hνc) (by positivity), Kmc, fun P0 hν => ?_⟩
  have hνm' : P0.ν0 ≤ νm := hν.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hνc' : P0.ν0 ≤ νc := hν.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hν10 : P0.ν0 ≤ kTip / 10 := hν.trans (min_le_right _ _)
  have hν0 := P0.ν0_pos
  obtain ⟨Cm, c1m, hCm, hc1m, hcm⟩ := hmid P0 hνm'
  obtain ⟨Cs, c1s, hc1s, hs⟩ := weightHyp_wSharpOf D.toOuterTipDatum P0 hν10
  obtain ⟨C0c, c1c, hc1c, hcs⟩ := chiTildeOf_scaleHyp D.toOuterTipDatum P0 hν10
  obtain ⟨c1e, hc1e, he⟩ := epsUOf_eq D P0 hν10
  obtain ⟨c1x, hc1x, hx⟩ := xj1Of_le_two_mul D.toOuterTipDatum P0 hν10
  set Css : ℝ := wrL Cs Cm C0c + wrL Cs Cm C0c ^ 2 with hCss
  set Cj : ℝ := max (Cm + Cm ^ 2) (Css + Css ^ 2) with hCj
  set BD : ℝ := Cm + Css + Real.log 2 with hBD
  set K : ℝ := 3 * Cj + B * BD + 4 * B * Cj with hK
  refine ⟨max Cm (K + K ^ 2), le_trans hCm (le_max_left _ _), fun P hP hKδ hCI => ?_⟩
  subst hP
  obtain ⟨Cmc, c1mc, hCmc, hc1mc, hmcc⟩ := hmc P hνc' hKδ hCI
  obtain ⟨Chc, hChc, hhcu⟩ := high_closeOf D P.toCutoffParams hν10
  obtain ⟨c1hc, hc1hc, hhc⟩ := hhcu P rfl
  refine ⟨4 * max Cmc Chc, max (max (max (max c1m c1s) (max c1c c1e)) (max c1x c1mc))
    (max (max c1hc (4 / P.ν0)) (max (4 * a0 / P.ν0) (2 * ((P.n0 : ℝ) + 1) / P.ν0 + 1))),
    by positivity, le_trans hc1m (le_trans ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_left _ _))), fun c hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hcm', hcs'⟩, hcc', hce'⟩, hcx', hcmc'⟩, ⟨hchc, hc4⟩, hc4a, hcn0⟩ := hc
  have hc0 : 0 < c := by
    have : 0 < 4 / P.ν0 := by positivity
    linarith
  have hcN : 2 / P.ν0 ≤ c := by
    have : 2 / P.ν0 ≤ 4 / P.ν0 := div_le_div_of_nonneg_right (by norm_num) hν0.le
    linarith
  obtain ⟨t, t1, t2, t3, hS, hts1, hts2, hw⟩ := hcm c hcm'
  have hsc := hcs c hcc'
  obtain ⟨V, V1, V2, hV, hVa⟩ := hs P rfl c hcs'
  obtain ⟨ws, ws1, ws2, hWs, hWsa⟩ := weight_ratio_sq hS hsc hV
  obtain ⟨wm, wm1, wm2, hWm, hwmk⟩ := hw P rfl
  set Nn : ℕ := Nsplit P.toCutoffParams c with hNn
  have hNge := nsplit_ge P.toCutoffParams hcN
  have hNle : (Nn : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hN2 : (2 : ℝ) ≤ Nn := by
    have : 4 ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hc4; linarith
    linarith only [hNge.2, this]
  have hN2' : 2 ≤ Nn := by exact_mod_cast hN2
  have hNa0 : 2 * a0 ≤ (Nn : ℝ) := by
    have : 4 * a0 ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hc4a; linarith
    linarith only [hNge.2, this]
  have hNn0 : P.n0 < Nn := by
    have : 2 * ((P.n0 : ℝ) + 1) ≤ P.ν0 * c := by
      have h := hcn0
      have : 2 * ((P.n0 : ℝ) + 1) / P.ν0 ≤ c := by linarith
      rw [div_le_iff₀ hν0] at this; linarith
    have h2 : (P.n0 : ℝ) < Nn := by linarith only [hNge.2, this]
    exact_mod_cast h2
  have hxd : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nn →
      epsUOf D P c k = t1 (k : ℝ) / deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ) *
        (etaOf D P c k * xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ)) := fun k hk2 hk =>
    he c hce' t t1 t2 t3 Cm hS hts1 P rfl k hk2 hk
  have hwsk : ∀ k : ℕ, 1 ≤ k → ws (k : ℝ) = (t1 (k : ℝ) / deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ)) ^ 2 *
      (etaSharpOf D.toOuterTipDatum P c (k : ℝ) * xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ)) ^ 2 := fun k hk => by
    rw [hWsa (k : ℝ) (by exact_mod_cast hk), hVa (k : ℝ) (by exact_mod_cast hk)]
  have hℓ0 : 0 ≤ c ^ (-1 : ℝ) * Real.log c := by
    have hc1 : 1 ≤ c := by
      have : 1 ≤ 4 / P.ν0 := by rw [le_div_iff₀ hν0]; linarith only [hν0, P.ν0_lt_one]
      linarith
    have := Real.log_nonneg hc1
    have := Real.rpow_pos_of_pos hc0 (-1 : ℝ)
    positivity
  obtain ⟨hcl1, hpos, hle1, hle2⟩ := hmcc c hcmc'
  have hxN := hx c hcx' (Nn : ℝ) (by linarith only [hNge.2, hν0, hc0, mul_pos hν0 hc0]) (by linarith only [hN2])
  have ht1N := hS.pos (Nn : ℝ) (by linarith only [hN2])
  have hχN := hsc.pos (Nn : ℝ) (by linarith only [hN2])
  have hrN : 0 < (t1 (Nn : ℝ) / deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (Nn : ℝ)) ^ 2 *
      xj1Of D.toOuterStripDatum P.toCutoffParams c (Nn : ℝ) ^ 2 := by
    have := hxN.1
    positivity
  have hwmN : wm (Nn : ℝ) = ((t1 (Nn : ℝ) / deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (Nn : ℝ)) ^ 2 *
      xj1Of D.toOuterStripDatum P.toCutoffParams c (Nn : ℝ) ^ 2) * etaOf D P c Nn ^ 2 := by
    rw [hwmk Nn hNn0 hNa0 le_rfl, hxd Nn hN2' (by omega)]; ring
  have hwsN : ws (Nn : ℝ) = ((t1 (Nn : ℝ) / deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (Nn : ℝ)) ^ 2 *
      xj1Of D.toOuterStripDatum P.toCutoffParams c (Nn : ℝ) ^ 2) * etaSharpOf D.toOuterTipDatum P c (Nn : ℝ) ^ 2 := by
    rw [hwsk Nn (by omega)]; ring
  have hr1 : ws (Nn : ℝ) ≤ wm (Nn : ℝ) := by
    rw [hwmN, hwsN]; exact mul_le_mul_of_nonneg_left hle1 hrN.le
  have hr2 : wm (Nn : ℝ) ≤ 2 * ws (Nn : ℝ) := by
    rw [hwmN, hwsN]
    have := mul_le_mul_of_nonneg_left hle2 hrN.le
    linarith only [this]
  have hDN1 : Real.log (ws (Nn : ℝ)) ≤ Real.log (wm (Nn : ℝ)) := Real.log_le_log (hWs.pos _ (by linarith only [hN2])) hr1
  have hDN2 : Real.log (wm (Nn : ℝ)) ≤ Real.log 2 + Real.log (ws (Nn : ℝ)) := by
    rw [← Real.log_mul (by norm_num) (hWs.pos _ (by linarith only [hN2])).ne']
    exact Real.log_le_log (hWm.pos _ (by linarith only [hN2])) hr2
  have hCss0 : 0 ≤ Css := hWs.c0
  have hLm := logReg_log (f := wm) (f1 := wm1) (f2 := wm2) (C := Cm) hWm.d0 hWm.d1 hWm.pos hWm.b1 hWm.b2
  have hLs := logReg_log (f := ws) (f1 := ws1) (f2 := ws2) (C := Css) hWs.d0 hWs.d1 hWs.pos hWs.b1 hWs.b2
  have hLm' := hLm.mono (le_max_left _ _ : Cm + Cm ^ 2 ≤ Cj)
  have hLs' := hLs.mono (le_max_right _ _ : Css + Css ^ 2 ≤ Cj)
  have hosc : ∀ (C x : ℝ), 0 ≤ C → |x| ≤ (Nn : ℝ) / 2 → 2 * C * |x| / (Nn : ℝ) ≤ C := fun C x hC hx => by
    rw [div_le_iff₀ (by linarith only [hN2])]
    nlinarith only [mul_le_mul_of_nonneg_left hx hC]
  have hD : ∀ a : ℝ, (Nn : ℝ) / 2 ≤ a → a ≤ 2 * ((Nn : ℝ) / 2) →
      |Real.log (wm a) - Real.log (ws a)| ≤ BD := fun a ha1 ha2 => by
    have hNa : |a - (Nn : ℝ)| ≤ (Nn : ℝ) / 2 := by
      rw [abs_le]; constructor <;> linarith only [ha1, ha2]
    have h1 := (log_ratio_bound hCm hWm.d0 hWm.pos hWm.b1 hN2 hNa).trans (hosc Cm _ hCm hNa)
    have h2 := (log_ratio_bound hCss0 hWs.d0 hWs.pos hWs.b1 hN2 hNa).trans (hosc Css _ hCss0 hNa)
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    rw [abs_le]
    constructor <;> linarith only [h1'.1, h1'.2, h2'.1, h2'.2, hDN1, hDN2, hBD]
  obtain ⟨L, L1, L2, hL, hLeq1, hLeq2, hLα⟩ := hint _ _ _ _ _ _ Cj BD ((Nn : ℝ) / 2) hLm' hLs' (by linarith only [hN2]) hD
  have hwh := hL.exp_weight
  refine ⟨t, t1, t2, t3, scaleHyp_mono hS (le_max_left _ _), hts1, hts2, _, _, _,
    weightHyp_mono hwh (le_max_right _ _), fun k hn hk2 hkN => ?_⟩
  have ha1 : (1 : ℝ) ≤ a0 := ha0
  have hk2' : 2 ≤ k := by
    have : (2 : ℝ) ≤ k := by linarith only [hk2, ha1]
    exact_mod_cast this
  have hk1n : 1 ≤ k := by omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1n
  have hwmpos := hWm.pos (k : ℝ) hk1
  have hwspos := hWs.pos (k : ℝ) hk1
  have hdiff : ws (k : ℝ) - epsUOf D P c k ^ 2 =
      ((t1 (k : ℝ) / deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ)) ^ 2 *
        xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) ^ 2) *
      (etaSharpOf D.toOuterTipDatum P c (k : ℝ) ^ 2 - etaOf D P c k ^ 2) := by
    rw [hwsk k hk1n, hxd k hk2' hkN]; ring
  have hCθ : 0 ≤ 4 * max Cmc Chc * (c ^ (-1 : ℝ) * Real.log c) * t1 (k : ℝ) ^ 2 := by
    have : 0 ≤ max Cmc Chc := le_trans hCmc (le_max_left _ _)
    positivity
  by_cases hA : 2 * k ≤ Nn
  · have hkM : (k : ℝ) ≤ (Nn : ℝ) / 2 := by
      have : (2 * k : ℝ) ≤ Nn := by exact_mod_cast hA
      linarith only [this]
    have e1 : Real.exp (L (k : ℝ)) = wm (k : ℝ) := by
      rw [hLeq1 _ hkM]; exact Real.exp_log hwmpos
    show |Real.exp (L (k : ℝ)) - epsUOf D P c k ^ 2| ≤ _
    rw [e1, hwmk k hn hk2 (by exact_mod_cast (by omega : k ≤ Nn)), sub_self, abs_zero]
    exact hCθ
  · push Not at hA
    have hρ : ((t1 (k : ℝ) / deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ)) ^ 2 *
        xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) ^ 2) ≤ 4 * t1 (k : ℝ) ^ 2 := by
      have hkq : P.ν0 * c / 4 ≤ (k : ℝ) := by
        have : (Nn : ℝ) < 2 * k := by exact_mod_cast hA
        linarith only [this, hNge.2]
      have hkc : (k : ℝ) ≤ 2 * (Nn : ℝ) := by exact_mod_cast hkN
      obtain ⟨hxp, hxl⟩ := hx c hcx' (k : ℝ) hkq hkc
      have hχ := hsc.pos (k : ℝ) hk1
      have hq : xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) /
          deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hχ]; linarith only [hxl]
      have e : (t1 (k : ℝ) / deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ)) ^ 2 *
            xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) ^ 2 =
          t1 (k : ℝ) ^ 2 * (xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) /
            deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ)) ^ 2 := by
        field_simp
      rw [e]
      have : (xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) /
          deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ)) ^ 2 ≤ 4 := by
        have h0 : 0 ≤ xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) /
            deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ) := by positivity
        nlinarith only [hq, h0]
      nlinarith only [this, sq_nonneg (t1 (k : ℝ))]
    have hρ0 : 0 ≤ (t1 (k : ℝ) / deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ)) ^ 2 *
        xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) ^ 2 := by positivity
    have hbd : ∀ C : ℝ, 0 ≤ C → C ≤ max Cmc Chc →
        ((t1 (k : ℝ) / deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ)) ^ 2 *
          xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) ^ 2) *
          (C * (c ^ (-1 : ℝ) * Real.log c)) ≤ 4 * max Cmc Chc * (c ^ (-1 : ℝ) * Real.log c) * t1 (k : ℝ) ^ 2 :=
      fun C hC hCm' => by
        have h1 := mul_le_mul hρ (mul_le_mul_of_nonneg_right hCm' hℓ0) (by positivity) (by positivity)
        nlinarith only [h1]
    show |Real.exp (L (k : ℝ)) - epsUOf D P c k ^ 2| ≤ _
    by_cases hB' : k ≤ Nn
    · obtain ⟨α, h0, h1, hLa⟩ := hLα (k : ℝ)
      have hLa' : L (k : ℝ) = Real.log (ws (k : ℝ)) + α * (Real.log (wm (k : ℝ)) - Real.log (ws (k : ℝ))) := hLa
      have hwe : wm (k : ℝ) = epsUOf D P c k ^ 2 := hwmk k hn hk2 (by exact_mod_cast hB')
      have hg := geom_between (a := Real.log (wm (k : ℝ))) (b := Real.log (ws (k : ℝ))) h0 h1
      rw [Real.exp_log hwmpos, Real.exp_log hwspos, ← hLa', hwe] at hg
      refine hg.trans ?_
      rw [hdiff, abs_mul, abs_of_nonneg hρ0]
      have hclose : |etaSharpOf D.toOuterTipDatum P c (k : ℝ) ^ 2 - etaOf D P c k ^ 2| ≤ Cmc * (c ^ (-1 : ℝ) * Real.log c) := by
        rw [abs_sub_comm]; exact (hcl1 k hA hB').2
      exact (mul_le_mul_of_nonneg_left hclose hρ0).trans (hbd Cmc hCmc (le_max_left _ _))
    · push Not at hB'
      have hkM : 2 * ((Nn : ℝ) / 2) ≤ (k : ℝ) := by
        have : (Nn : ℝ) < k := by exact_mod_cast hB'
        linarith only [this]
      have e1 : Real.exp (L (k : ℝ)) = ws (k : ℝ) := by
        rw [hLeq2 _ hkM]; exact Real.exp_log hwspos
      rw [e1, hdiff, abs_mul, abs_of_nonneg hρ0]
      have hclose : |etaSharpOf D.toOuterTipDatum P c (k : ℝ) ^ 2 - etaOf D P c k ^ 2| ≤ Chc * (c ^ (-1 : ℝ) * Real.log c) := by
        rw [abs_sub_comm]; exact hhc c hchc k hB' hkN
      exact (mul_le_mul_of_nonneg_left hclose hρ0).trans (hbd Chc hChc (le_max_right _ _))

theorem width_weight : ∃ a0 : ℝ, 1 ≤ a0 ∧ ∃ νs : ℝ, 0 < νs ∧ ∃ Km : ℝ → ℝ, ∀ P0 : CutoffParams, P0.ν0 ≤ νs →
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ P : UpperParams, P.toCutoffParams = P0 → Km P0.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI →
      ∃ Cθ c1 : ℝ, 0 ≤ Cθ ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
        ∃ t t1 t2 t3 : ℝ → ℝ, ScaleHyp t t1 t2 t3 C0 ∧
          (∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P0 c : ℝ) → t a = kappaComb * sigmaHat P0 c (chiTilde P0 c a)) ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P0 c → t k = -uSite P0 c k) ∧
          ∃ w w1 w2 : ℝ → ℝ, WeightHyp w w1 w2 C0 ∧
            ∀ k : ℕ, P.n0 < k → 2 * a0 ≤ (k : ℝ) → k ≤ 2 * Nsplit P0 c →
              |w (k : ℝ) - epsU P c k ^ 2| ≤ Cθ * (c ^ (-1 : ℝ) * Real.log c) * t1 (k : ℝ) ^ 2 := by
  obtain ⟨a0, ha0, νm, hνm, hmid⟩ := width_weight_mid
  obtain ⟨νc, hνc, Kmc, hmc⟩ := mid_close
  obtain ⟨B, hB, hint⟩ := logReg_interp
  have hkt := kTip_pos
  refine ⟨a0, ha0, min (min νm νc) (kTip / 10), lt_min (lt_min hνm hνc) (by positivity), Kmc, fun P0 hν => ?_⟩
  have hνm' : P0.ν0 ≤ νm := hν.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hνc' : P0.ν0 ≤ νc := hν.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hν10 : P0.ν0 ≤ kTip / 10 := hν.trans (min_le_right _ _)
  have hν0 := P0.ν0_pos
  obtain ⟨Cm, c1m, hCm, hc1m, hcm⟩ := hmid P0 hνm'
  obtain ⟨Cs, c1s, hc1s, hs⟩ := weightHyp_wSharp P0 hν10
  obtain ⟨C0c, c1c, hc1c, hcs⟩ := chiTilde_scaleHyp P0 hν10
  obtain ⟨c1e, hc1e, he⟩ := epsU_eq P0 hν10
  obtain ⟨c1x, hc1x, hx⟩ := xj1_le_two_mul P0 hν10
  set Css : ℝ := wrL Cs Cm C0c + wrL Cs Cm C0c ^ 2 with hCss
  set Cj : ℝ := max (Cm + Cm ^ 2) (Css + Css ^ 2) with hCj
  set BD : ℝ := Cm + Css + Real.log 2 with hBD
  set K : ℝ := 3 * Cj + B * BD + 4 * B * Cj with hK
  refine ⟨max Cm (K + K ^ 2), le_trans hCm (le_max_left _ _), fun P hP hKδ hCI => ?_⟩
  subst hP
  obtain ⟨Cmc, c1mc, hCmc, hc1mc, hmcc⟩ := hmc P hνc' hKδ hCI
  obtain ⟨Chc, hChc, hhcu⟩ := high_close P.toCutoffParams hν10
  obtain ⟨c1hc, hc1hc, hhc⟩ := hhcu P rfl
  refine ⟨4 * max Cmc Chc, max (max (max (max c1m c1s) (max c1c c1e)) (max c1x c1mc))
    (max (max c1hc (4 / P.ν0)) (max (4 * a0 / P.ν0) (2 * ((P.n0 : ℝ) + 1) / P.ν0 + 1))),
    by positivity, le_trans hc1m (le_trans ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_left _ _))), fun c hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hcm', hcs'⟩, hcc', hce'⟩, hcx', hcmc'⟩, ⟨hchc, hc4⟩, hc4a, hcn0⟩ := hc
  have hc0 : 0 < c := by
    have : 0 < 4 / P.ν0 := by positivity
    linarith
  have hcN : 2 / P.ν0 ≤ c := by
    have : 2 / P.ν0 ≤ 4 / P.ν0 := div_le_div_of_nonneg_right (by norm_num) hν0.le
    linarith
  obtain ⟨t, t1, t2, t3, hS, hts1, hts2, hw⟩ := hcm c hcm'
  have hsc := hcs c hcc'
  obtain ⟨V, V1, V2, hV, hVa⟩ := hs P rfl c hcs'
  obtain ⟨ws, ws1, ws2, hWs, hWsa⟩ := weight_ratio_sq hS hsc hV
  obtain ⟨wm, wm1, wm2, hWm, hwmk⟩ := hw P rfl
  -- basic facts about `N`
  set Nn : ℕ := Nsplit P.toCutoffParams c with hNn
  have hNge := nsplit_ge P.toCutoffParams hcN
  have hNle : (Nn : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hN2 : (2 : ℝ) ≤ Nn := by
    have : 4 ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hc4; linarith
    linarith only [hNge.2, this]
  have hN2' : 2 ≤ Nn := by exact_mod_cast hN2
  have hNa0 : 2 * a0 ≤ (Nn : ℝ) := by
    have : 4 * a0 ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hc4a; linarith
    linarith only [hNge.2, this]
  have hNn0 : P.n0 < Nn := by
    have : 2 * ((P.n0 : ℝ) + 1) ≤ P.ν0 * c := by
      have h := hcn0
      have : 2 * ((P.n0 : ℝ) + 1) / P.ν0 ≤ c := by linarith
      rw [div_le_iff₀ hν0] at this; linarith
    have h2 : (P.n0 : ℝ) < Nn := by linarith only [hNge.2, this]
    exact_mod_cast h2
  -- the mid weight is exact at the integer sites up to `N`
  have hxd : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nn → epsU P c k = t1 (k : ℝ) / deriv (chiTilde P.toCutoffParams c) (k : ℝ) *
      (eta P c k * xj1 P.toCutoffParams c (k : ℝ)) := fun k hk2 hk =>
    he c hce' t t1 t2 t3 Cm hS hts1 P rfl k hk2 hk
  have hwsk : ∀ k : ℕ, 1 ≤ k → ws (k : ℝ) = (t1 (k : ℝ) / deriv (chiTilde P.toCutoffParams c) (k : ℝ)) ^ 2 *
      (etaSharp P c (k : ℝ) * xj1 P.toCutoffParams c (k : ℝ)) ^ 2 := fun k hk => by
    rw [hWsa (k : ℝ) (by exact_mod_cast hk), hVa (k : ℝ) (by exact_mod_cast hk)]
  have hℓ0 : 0 ≤ c ^ (-1 : ℝ) * Real.log c := by
    have hc1 : 1 ≤ c := by
      have : 1 ≤ 4 / P.ν0 := by rw [le_div_iff₀ hν0]; linarith only [hν0, P.ν0_lt_one]
      linarith
    have := Real.log_nonneg hc1
    have := Real.rpow_pos_of_pos hc0 (-1 : ℝ)
    positivity
  -- the point `k = N`
  obtain ⟨hcl1, hpos, hle1, hle2⟩ := hmcc c hcmc'
  have hxN := hx c hcx' (Nn : ℝ) (by linarith only [hNge.2, hν0, hc0, mul_pos hν0 hc0]) (by linarith only [hN2])
  have ht1N := hS.pos (Nn : ℝ) (by linarith only [hN2])
  have hχN := hsc.pos (Nn : ℝ) (by linarith only [hN2])
  have hrN : 0 < (t1 (Nn : ℝ) / deriv (chiTilde P.toCutoffParams c) (Nn : ℝ)) ^ 2 * xj1 P.toCutoffParams c (Nn : ℝ) ^ 2 := by
    have := hxN.1
    positivity
  have hwmN : wm (Nn : ℝ) = ((t1 (Nn : ℝ) / deriv (chiTilde P.toCutoffParams c) (Nn : ℝ)) ^ 2 *
      xj1 P.toCutoffParams c (Nn : ℝ) ^ 2) * eta P c Nn ^ 2 := by
    rw [hwmk Nn hNn0 hNa0 le_rfl, hxd Nn hN2' (by omega)]; ring
  have hwsN : ws (Nn : ℝ) = ((t1 (Nn : ℝ) / deriv (chiTilde P.toCutoffParams c) (Nn : ℝ)) ^ 2 *
      xj1 P.toCutoffParams c (Nn : ℝ) ^ 2) * etaSharp P c (Nn : ℝ) ^ 2 := by
    rw [hwsk Nn (by omega)]; ring
  have hr1 : ws (Nn : ℝ) ≤ wm (Nn : ℝ) := by
    rw [hwmN, hwsN]; exact mul_le_mul_of_nonneg_left hle1 hrN.le
  have hr2 : wm (Nn : ℝ) ≤ 2 * ws (Nn : ℝ) := by
    rw [hwmN, hwsN]
    have := mul_le_mul_of_nonneg_left hle2 hrN.le
    linarith only [this]
  have hDN1 : Real.log (ws (Nn : ℝ)) ≤ Real.log (wm (Nn : ℝ)) := Real.log_le_log (hWs.pos _ (by linarith only [hN2])) hr1
  have hDN2 : Real.log (wm (Nn : ℝ)) ≤ Real.log 2 + Real.log (ws (Nn : ℝ)) := by
    rw [← Real.log_mul (by norm_num) (hWs.pos _ (by linarith only [hN2])).ne']
    exact Real.log_le_log (hWm.pos _ (by linarith only [hN2])) hr2
  have hCss0 : 0 ≤ Css := hWs.c0
  have hLm := logReg_log (f := wm) (f1 := wm1) (f2 := wm2) (C := Cm) hWm.d0 hWm.d1 hWm.pos hWm.b1 hWm.b2
  have hLs := logReg_log (f := ws) (f1 := ws1) (f2 := ws2) (C := Css) hWs.d0 hWs.d1 hWs.pos hWs.b1 hWs.b2
  have hLm' := hLm.mono (le_max_left _ _ : Cm + Cm ^ 2 ≤ Cj)
  have hLs' := hLs.mono (le_max_right _ _ : Css + Css ^ 2 ≤ Cj)
  have hosc : ∀ (C x : ℝ), 0 ≤ C → |x| ≤ (Nn : ℝ) / 2 → 2 * C * |x| / (Nn : ℝ) ≤ C := fun C x hC hx => by
    rw [div_le_iff₀ (by linarith only [hN2])]
    nlinarith only [mul_le_mul_of_nonneg_left hx hC]
  have hD : ∀ a : ℝ, (Nn : ℝ) / 2 ≤ a → a ≤ 2 * ((Nn : ℝ) / 2) →
      |Real.log (wm a) - Real.log (ws a)| ≤ BD := fun a ha1 ha2 => by
    have hNa : |a - (Nn : ℝ)| ≤ (Nn : ℝ) / 2 := by
      rw [abs_le]; constructor <;> linarith only [ha1, ha2]
    have h1 := (log_ratio_bound hCm hWm.d0 hWm.pos hWm.b1 hN2 hNa).trans (hosc Cm _ hCm hNa)
    have h2 := (log_ratio_bound hCss0 hWs.d0 hWs.pos hWs.b1 hN2 hNa).trans (hosc Css _ hCss0 hNa)
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    rw [abs_le]
    constructor <;> linarith only [h1'.1, h1'.2, h2'.1, h2'.2, hDN1, hDN2, hBD]
  obtain ⟨L, L1, L2, hL, hLeq1, hLeq2, hLα⟩ := hint _ _ _ _ _ _ Cj BD ((Nn : ℝ) / 2) hLm' hLs' (by linarith only [hN2]) hD
  have hwh := hL.exp_weight
  refine ⟨t, t1, t2, t3, scaleHyp_mono hS (le_max_left _ _), hts1, hts2, _, _, _,
    weightHyp_mono hwh (le_max_right _ _), fun k hn hk2 hkN => ?_⟩
  have ha1 : (1 : ℝ) ≤ a0 := ha0
  have hk2' : 2 ≤ k := by
    have : (2 : ℝ) ≤ k := by linarith only [hk2, ha1]
    exact_mod_cast this
  have hk1n : 1 ≤ k := by omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1n
  have hwmpos := hWm.pos (k : ℝ) hk1
  have hwspos := hWs.pos (k : ℝ) hk1
  have hdiff : ws (k : ℝ) - epsU P c k ^ 2 = ((t1 (k : ℝ) / deriv (chiTilde P.toCutoffParams c) (k : ℝ)) ^ 2 *
      xj1 P.toCutoffParams c (k : ℝ) ^ 2) * (etaSharp P c (k : ℝ) ^ 2 - eta P c k ^ 2) := by
    rw [hwsk k hk1n, hxd k hk2' hkN]; ring
  have hCθ : 0 ≤ 4 * max Cmc Chc * (c ^ (-1 : ℝ) * Real.log c) * t1 (k : ℝ) ^ 2 := by
    have : 0 ≤ max Cmc Chc := le_trans hCmc (le_max_left _ _)
    positivity
  by_cases hA : 2 * k ≤ Nn
  · -- below the join region: the weight is exactly `ε_u²`
    have hkM : (k : ℝ) ≤ (Nn : ℝ) / 2 := by
      have : (2 * k : ℝ) ≤ Nn := by exact_mod_cast hA
      linarith only [this]
    have e1 : Real.exp (L (k : ℝ)) = wm (k : ℝ) := by
      rw [hLeq1 _ hkM]; exact Real.exp_log hwmpos
    show |Real.exp (L (k : ℝ)) - epsU P c k ^ 2| ≤ _
    rw [e1, hwmk k hn hk2 (by exact_mod_cast (by omega : k ≤ Nn)), sub_self, abs_zero]
    exact hCθ
  · push Not at hA
    have hρ : ((t1 (k : ℝ) / deriv (chiTilde P.toCutoffParams c) (k : ℝ)) ^ 2 * xj1 P.toCutoffParams c (k : ℝ) ^ 2) ≤
        4 * t1 (k : ℝ) ^ 2 := by
      have hkq : P.ν0 * c / 4 ≤ (k : ℝ) := by
        have : (Nn : ℝ) < 2 * k := by exact_mod_cast hA
        linarith only [this, hNge.2]
      have hkc : (k : ℝ) ≤ 2 * (Nn : ℝ) := by exact_mod_cast hkN
      obtain ⟨hxp, hxl⟩ := hx c hcx' (k : ℝ) hkq hkc
      have hχ := hsc.pos (k : ℝ) hk1
      have hq : xj1 P.toCutoffParams c (k : ℝ) / deriv (chiTilde P.toCutoffParams c) (k : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hχ]; linarith only [hxl]
      have e : (t1 (k : ℝ) / deriv (chiTilde P.toCutoffParams c) (k : ℝ)) ^ 2 * xj1 P.toCutoffParams c (k : ℝ) ^ 2 =
          t1 (k : ℝ) ^ 2 * (xj1 P.toCutoffParams c (k : ℝ) / deriv (chiTilde P.toCutoffParams c) (k : ℝ)) ^ 2 := by
        field_simp
      rw [e]
      have : (xj1 P.toCutoffParams c (k : ℝ) / deriv (chiTilde P.toCutoffParams c) (k : ℝ)) ^ 2 ≤ 4 := by
        have h0 : 0 ≤ xj1 P.toCutoffParams c (k : ℝ) / deriv (chiTilde P.toCutoffParams c) (k : ℝ) := by positivity
        nlinarith only [hq, h0]
      nlinarith only [this, sq_nonneg (t1 (k : ℝ))]
    have hρ0 : 0 ≤ (t1 (k : ℝ) / deriv (chiTilde P.toCutoffParams c) (k : ℝ)) ^ 2 * xj1 P.toCutoffParams c (k : ℝ) ^ 2 := by
      positivity
    have hbd : ∀ C : ℝ, 0 ≤ C → C ≤ max Cmc Chc →
        ((t1 (k : ℝ) / deriv (chiTilde P.toCutoffParams c) (k : ℝ)) ^ 2 * xj1 P.toCutoffParams c (k : ℝ) ^ 2) *
          (C * (c ^ (-1 : ℝ) * Real.log c)) ≤ 4 * max Cmc Chc * (c ^ (-1 : ℝ) * Real.log c) * t1 (k : ℝ) ^ 2 :=
      fun C hC hCm' => by
        have h1 := mul_le_mul hρ (mul_le_mul_of_nonneg_right hCm' hℓ0) (by positivity) (by positivity)
        nlinarith only [h1]
    show |Real.exp (L (k : ℝ)) - epsU P c k ^ 2| ≤ _
    by_cases hB' : k ≤ Nn
    · -- the join region `N/2 < k ≤ N`
      obtain ⟨α, h0, h1, hLa⟩ := hLα (k : ℝ)
      have hLa' : L (k : ℝ) = Real.log (ws (k : ℝ)) + α * (Real.log (wm (k : ℝ)) - Real.log (ws (k : ℝ))) := hLa
      have hwe : wm (k : ℝ) = epsU P c k ^ 2 := hwmk k hn hk2 (by exact_mod_cast hB')
      have hg := geom_between (a := Real.log (wm (k : ℝ))) (b := Real.log (ws (k : ℝ))) h0 h1
      rw [Real.exp_log hwmpos, Real.exp_log hwspos, ← hLa', hwe] at hg
      refine hg.trans ?_
      rw [hdiff, abs_mul, abs_of_nonneg hρ0]
      have hclose : |etaSharp P c (k : ℝ) ^ 2 - eta P c k ^ 2| ≤ Cmc * (c ^ (-1 : ℝ) * Real.log c) := by
        rw [abs_sub_comm]; exact (hcl1 k hA hB').2
      exact (mul_le_mul_of_nonneg_left hclose hρ0).trans (hbd Cmc hCmc (le_max_left _ _))
    · push Not at hB'
      have hkM : 2 * ((Nn : ℝ) / 2) ≤ (k : ℝ) := by
        have : (Nn : ℝ) < k := by exact_mod_cast hB'
        linarith only [this]
      have e1 : Real.exp (L (k : ℝ)) = ws (k : ℝ) := by
        rw [hLeq2 _ hkM]; exact Real.exp_log hwspos
      rw [e1, hdiff, abs_mul, abs_of_nonneg hρ0]
      have hclose : |etaSharp P c (k : ℝ) ^ 2 - eta P c k ^ 2| ≤ Chc * (c ^ (-1 : ℝ) * Real.log c) := by
        rw [abs_sub_comm]; exact hhc c hchc k hB' hkN
      exact (mul_le_mul_of_nonneg_left hclose hρ0).trans (hbd Chc hChc (le_max_right _ _))

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.width_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms width_weight

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
