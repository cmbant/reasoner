module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5BridgeGlobal
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidPts

/-!
# FIVE-U assembly A4, near-`N` Mid cells: the sharp comparison weight

`near_weightOf D`: the sharp (`C_buf`) weight `ws_k = ρ_k η♯_k²`, `ρ_k = (t'(k) xj1(k)/χ̃'(k))²`, over an arbitrary
`D : UpperDatum`, is a global `WeightHyp` function (the construction of `bridge_global`, `w_sharp` branch, with NO
mid-height closeness) which is `P_0`-close to `ε_{k,u}²` on `(N, 2N]`:
`|ws_k - ε_{k,u}²| ≤ C_h c⁻¹ log c t'(k)²`, `C_h = 4 C_hc` (`high_closeOf`, `P_0` only).  Class: proved.

`near_weight` (the Virasoro statement, unchanged) is the transfer of `near_weightOf virasoroUpperDatum` through the
large-`c` Virasoro bridges (`wtipOf_virasoro_eventually`, `chiTildeOf_virasoro_fun`, `etaSharpOf_virasoro`).  On `k ≤ N`
the one-sided comparison `ws_k ≤ ε_{k,u}²` is `UpperA4MidPts.etaSharp_sq_le_eta_sq` (from `coshm1_ge_II`), with no error
term and no `C_I`.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNearW

open FormalResearch.ModularBootstrap.FiveTerm UpperDesign UpperE1 UpperE6 UpperE8 OuterStrip FormalResearch.Special
  FormalResearch.ModularBootstrap.Upper.Comb

/-- The Virasoro `xj1` is the Virasoro-datum `xj1Of` (`McOf` and `chiShOf` of the Virasoro strip datum are `Mc` and `chiSh`). -/
lemma xj1Of_virasoro_eq (P : CutoffParams) (c a : ℝ) :
    xj1Of virasoroOuterStripDatum P c a = xj1 P c a := rfl

set_option maxHeartbeats 1600000 in
/-- `near_weight` over an arbitrary datum `D : UpperDatum` (class: proved). -/
theorem near_weightOf (D : OuterStrip.UpperDatum) : ∃ νs : ℝ, 0 < νs ∧ ∀ P0 : CutoffParams, P0.ν0 ≤ νs →
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ P : UpperParams, P.toCutoffParams = P0 →
      ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
        ∃ t t1 t2 t3 : ℝ → ℝ, ScaleHyp t t1 t2 t3 C0 ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P0 c → t k = -uSiteOf D.toOuterTipDatum P0 c k) ∧
          (∀ a : ℝ, 1 ≤ a → 0 < deriv (chiTildeOf D.toOuterTipDatum P0 c) a) ∧
          (∀ a : ℝ, 1 ≤ a → 0 < coshm1II P c (chiTildeOf D.toOuterTipDatum P0 c a)) ∧
          (∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P0 c → epsUOf D P c k = t1 (k : ℝ) /
            deriv (chiTildeOf D.toOuterTipDatum P0 c) (k : ℝ) *
              (OuterStrip.etaOf D P c k * xj1Of D.toOuterStripDatum P0 c (k : ℝ))) ∧
          ∃ ws ws1 ws2 : ℝ → ℝ, WeightHyp ws ws1 ws2 C0 ∧
            (∀ k : ℕ, 1 ≤ k → ws (k : ℝ) =
              (t1 (k : ℝ) / deriv (chiTildeOf D.toOuterTipDatum P0 c) (k : ℝ)) ^ 2 *
                xj1Of D.toOuterStripDatum P0 c (k : ℝ) ^ 2 * etaSharpOf D.toOuterTipDatum P c (k : ℝ) ^ 2) ∧
            ∀ k : ℕ, Nsplit P0 c < k → k ≤ 2 * Nsplit P0 c →
              |ws (k : ℝ) - epsUOf D P c k ^ 2| ≤ Ch * (c ^ (-1 : ℝ) * Real.log c) * t1 (k : ℝ) ^ 2 := by
  obtain ⟨a0, ha0, νm, hνm, hmid⟩ := width_weight_midOf D
  have hkt := kTip_pos
  refine ⟨min νm (kTip / 10), lt_min hνm (by positivity), fun P0 hν => ?_⟩
  have hνm' : P0.ν0 ≤ νm := hν.trans (min_le_left _ _)
  have hν10 : P0.ν0 ≤ kTip / 10 := hν.trans (min_le_right _ _)
  have hν0 := P0.ν0_pos
  obtain ⟨Cm, c1m, hCm, hc1m, hcm⟩ := hmid P0 hνm'
  obtain ⟨Cs, c1s, hc1s, hs⟩ := weightHyp_wSharpOf D.toOuterTipDatum P0 hν10
  obtain ⟨C0c, c1c, hc1c, hcs⟩ := chiTildeOf_scaleHyp D.toOuterTipDatum P0 hν10
  obtain ⟨c1x, hc1x, hx⟩ := xj1Of_le_two_mul D.toOuterTipDatum P0 hν10
  obtain ⟨c1e, hc1e, he⟩ := epsUOf_eq D P0 hν10
  obtain ⟨Chc, hChc, hhcu⟩ := high_closeOf D P0 hν10
  obtain ⟨Cx, c1l, hCx, hc1l, hl⟩ := tilde_log_derivOf D.toOuterTipDatum P0 hν10
  set Css : ℝ := wrL Cs Cm C0c + wrL Cs Cm C0c ^ 2 with hCss
  refine ⟨max Cm Css, hCm.trans (le_max_left _ _), 4 * Chc, by positivity, fun P hP => ?_⟩
  subst hP
  obtain ⟨c1hc, hc1hc, hhc⟩ := hhcu P rfl
  refine ⟨max (max (max c1m c1s) (max c1c c1x)) (max (max c1hc c1e) (max c1l (max (12 / P.ν0) ((8 * P.Kδ) ^ 2 + 1)))), le_trans hc1m
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))), fun c hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcm', hcs'⟩, hcc', hcx'⟩, ⟨hchc, hce'⟩, hcl', hc12, hcK⟩ := hc
  have hc0 : 0 < c := by
    have : 0 < 12 / P.ν0 := by positivity
    linarith
  have hcN : 2 / P.ν0 ≤ c := by
    have : 2 / P.ν0 ≤ 12 / P.ν0 := div_le_div_of_nonneg_right (by norm_num) hν0.le
    linarith
  have hν12 : 12 ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hc12; linarith
  obtain ⟨t, t1, t2, t3, hS, hts1, hts2, -⟩ := hcm c hcm'
  have hsc := hcs c hcc'
  obtain ⟨V, V1, V2, hV, hVa⟩ := hs P rfl c hcs'
  obtain ⟨ws, ws1, ws2, hWs, hWsa⟩ := weight_ratio_sq hS hsc hV
  have hNge := nsplit_ge P.toCutoffParams hcN
  have hNle : (Nsplit P.toCutoffParams c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hN6 : (6 : ℝ) ≤ Nsplit P.toCutoffParams c := by linarith only [hNge.2, hν12]
  have hCb : Css ≤ max Cm Css := le_max_right _ _
  have hkq : ∀ k : ℕ, Nsplit P.toCutoffParams c < 2 * k → P.ν0 * c / 4 ≤ (k : ℝ) := fun k hk => by
    have : (Nsplit P.toCutoffParams c : ℝ) < 2 * k := by exact_mod_cast hk
    linarith only [this, hNge.2]
  have hk2 : ∀ k : ℕ, Nsplit P.toCutoffParams c < 2 * k → 2 ≤ k := fun k hk => by
    have : (6 : ℝ) < 2 * k := by
      have : (Nsplit P.toCutoffParams c : ℝ) < 2 * k := by exact_mod_cast hk
      linarith only [this, hN6]
    have : (2 : ℝ) ≤ k := by linarith only [this]
    exact_mod_cast this
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ → ℝ, ∀ a, ρ a = (t1 a / deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) a) ^ 2 *
      xj1Of D.toOuterStripDatum P.toCutoffParams c a ^ 2 := ⟨_, fun _ => rfl⟩
  have hwsk : ∀ k : ℕ, 1 ≤ k → ws (k : ℝ) = ρ (k : ℝ) * etaSharpOf D.toOuterTipDatum P c (k : ℝ) ^ 2 := fun k hk => by
    rw [hWsa (k : ℝ) (by exact_mod_cast hk), hVa (k : ℝ) (by exact_mod_cast hk), hρdef]; ring
  have hρ0 : ∀ a : ℝ, 0 ≤ ρ a := fun a => by rw [hρdef]; positivity
  have hℓ0 : 0 ≤ c ^ (-1 : ℝ) * Real.log c := by
    have hc1 : 1 ≤ c := by
      have : 1 ≤ 12 / P.ν0 := by rw [le_div_iff₀ hν0]; linarith only [hν0, P.ν0_lt_one]
      linarith
    have := Real.log_nonneg hc1
    have := Real.rpow_pos_of_pos hc0 (-1 : ℝ)
    positivity
  have hρle : ∀ k : ℕ, Nsplit P.toCutoffParams c < 2 * k → k ≤ 2 * Nsplit P.toCutoffParams c →
      ρ (k : ℝ) ≤ 4 * t1 (k : ℝ) ^ 2 := fun k hk hk2N => by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by have := hk2 k hk; omega : 1 ≤ k)
    have hkc : (k : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hk2N
    obtain ⟨hxp, hxl⟩ := hx c hcx' (k : ℝ) (hkq k hk) hkc
    have hχ := hsc.pos (k : ℝ) hk1
    have hq : xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) / deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hχ]; linarith only [hxl]
    have e : ρ (k : ℝ) = t1 (k : ℝ) ^ 2 *
        (xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) / deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ)) ^ 2 := by
      rw [hρdef]; field_simp
    rw [e]
    have h0 : 0 ≤ xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) / deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ) := by positivity
    have : (xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) / deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ)) ^ 2 ≤ 4 := by
      nlinarith only [hq, h0]
    nlinarith only [this, sq_nonneg (t1 (k : ℝ))]
  have hc1 : 1 < c := by
    have : 1 < 12 / P.ν0 := by rw [lt_div_iff₀ hν0]; linarith only [hν0, P.ν0_lt_one]
    linarith
  have hδ1 := delta_le_quarter P.toCutoffParams hcK
  have hδ0 : 0 < delta P.toCutoffParams c := by
    unfold delta
    have := P.Kδ_pos
    have : 0 < Real.log c := Real.log_pos hc1
    have : 0 < c ^ (-1 : ℝ) := Real.rpow_pos_of_pos hc0 _
    positivity
  refine ⟨t, t1, t2, t3, scaleHyp_mono hS (le_max_left _ _), hts2, fun a ha => hsc.pos a ha,
    fun a ha => (coshm1II_facts P hc1 ((hl c hcl' a ha).1) hδ0 hδ1).1,
    fun k hk2 hk => he c hce' t t1 t2 t3 Cm hS hts1 P rfl k hk2 hk, ws, ws1, ws2,
    weightHyp_mono hWs hCb, fun k hk => ?_, fun k hk hk2N => ?_⟩
  · rw [hwsk k hk, hρdef]
  · have hk' : Nsplit P.toCutoffParams c < 2 * k := by omega
    have hk1n : 1 ≤ k := by have := hk2 k hk'; omega
    have hxd : epsUOf D P c k = t1 (k : ℝ) / deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ) *
        (OuterStrip.etaOf D P c k * xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ)) :=
      he c hce' t t1 t2 t3 Cm hS hts1 P rfl k (hk2 k hk') hk2N
    have hdiff : ws (k : ℝ) - epsUOf D P c k ^ 2 =
        ρ (k : ℝ) * (etaSharpOf D.toOuterTipDatum P c (k : ℝ) ^ 2 - OuterStrip.etaOf D P c k ^ 2) := by
      rw [hwsk k hk1n, hxd, hρdef]; ring
    rw [hdiff, abs_mul, abs_of_nonneg (hρ0 _)]
    have hclose : |etaSharpOf D.toOuterTipDatum P c (k : ℝ) ^ 2 - OuterStrip.etaOf D P c k ^ 2| ≤
        Chc * (c ^ (-1 : ℝ) * Real.log c) := by
      rw [abs_sub_comm]; exact hhc c hchc k hk hk2N
    have h1 := mul_le_mul (hρle k hk' hk2N) hclose (abs_nonneg _) (by positivity)
    nlinarith only [h1]

set_option maxHeartbeats 1600000 in
/-- The Virasoro `near_weight` (statement unchanged): the transfer of `near_weightOf virasoroUpperDatum` through the
large-`c` Virasoro bridges (class: proved). -/
theorem near_weight : ∃ νs : ℝ, 0 < νs ∧ ∀ P0 : CutoffParams, P0.ν0 ≤ νs →
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ P : UpperParams, P.toCutoffParams = P0 →
      ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
        ∃ t t1 t2 t3 : ℝ → ℝ, ScaleHyp t t1 t2 t3 C0 ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P0 c → t k = -uSite P0 c k) ∧
          (∀ a : ℝ, 1 ≤ a → 0 < deriv (chiTilde P0 c) a) ∧
          (∀ a : ℝ, 1 ≤ a → 0 < coshm1II P c (chiTilde P0 c a)) ∧
          (∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P0 c → epsU P c k = t1 (k : ℝ) / deriv (chiTilde P0 c) (k : ℝ) *
            (eta P c k * xj1 P0 c (k : ℝ))) ∧
          ∃ ws ws1 ws2 : ℝ → ℝ, WeightHyp ws ws1 ws2 C0 ∧
            (∀ k : ℕ, 1 ≤ k → ws (k : ℝ) =
              (t1 (k : ℝ) / deriv (chiTilde P0 c) (k : ℝ)) ^ 2 * xj1 P0 c (k : ℝ) ^ 2 * etaSharp P c (k : ℝ) ^ 2) ∧
            ∀ k : ℕ, Nsplit P0 c < k → k ≤ 2 * Nsplit P0 c →
              |ws (k : ℝ) - epsU P c k ^ 2| ≤ Ch * (c ^ (-1 : ℝ) * Real.log c) * t1 (k : ℝ) ^ 2 := by
  obtain ⟨νs, hνs, hO⟩ := near_weightOf virasoroUpperDatum
  have hkt := kTip_pos
  refine ⟨min νs (kTip / 10), lt_min hνs (by positivity), fun P0 hν => ?_⟩
  have hνs' : P0.ν0 ≤ νs := hν.trans (min_le_left _ _)
  have hν10 : P0.ν0 ≤ kTip / 10 := hν.trans (min_le_right _ _)
  obtain ⟨C0, hC0, Ch, hCh, hP⟩ := hO P0 hνs'
  refine ⟨C0, hC0, Ch, hCh, fun P hPP => ?_⟩
  obtain ⟨c1, hc1, hc⟩ := hP P hPP
  obtain ⟨c2, hc2, hw⟩ := wtipOf_virasoro_eventually P0 hν10
  refine ⟨max c1 c2, hc1.trans (le_max_left _ _), fun c hcmax => ?_⟩
  have hcc1 : c1 ≤ c := (le_max_left _ _).trans hcmax
  have hcc2 : c2 ≤ c := (le_max_right _ _).trans hcmax
  have hc0 : 0 < c := by linarith
  obtain ⟨t, t1, t2, t3, hS, hts2, hpos, hcosh, heps, ws, ws1, ws2, hW, hws, herr⟩ := hc c hcc1
  obtain ⟨hu, hep, -, -, hee, -⟩ := hw c hcc2
  have e0 : chiTildeOf virasoroUpperDatum.toOuterTipDatum P0 c = chiTilde P0 c := chiTildeOf_virasoro_fun P0 hc0
  have hxj : ∀ a : ℝ, xj1Of virasoroUpperDatum.toOuterStripDatum P0 c a = xj1 P0 c a :=
    fun a => xj1Of_virasoro_eq P0 c a
  have hsa : ∀ a : ℝ, etaSharpOf virasoroUpperDatum.toOuterTipDatum P c a = etaSharp P c a :=
    fun a => etaSharpOf_virasoro P hc0 a
  refine ⟨t, t1, t2, t3, hS, fun k hk1 hk2 => ?_, fun a ha => ?_, fun a ha => ?_, fun k hk2 hk2N => ?_, ws, ws1, ws2,
    hW, fun k hk => ?_, fun k hk1 hk2 => ?_⟩
  · rw [hts2 k hk1 hk2, hu k]
  · have h := hpos a ha
    rw [e0] at h
    exact h
  · have h := hcosh a ha
    rw [e0] at h
    exact h
  · have h := heps k hk2 hk2N
    rw [hep P hPP k, (hee P hPP k (by omega) hk2N).2, hxj, e0] at h
    exact h
  · have h := hws k hk
    rw [e0, hxj, hsa] at h
    exact h
  · have h := herr k hk1 hk2
    rw [hep P hPP k] at h
    exact h

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNearW
