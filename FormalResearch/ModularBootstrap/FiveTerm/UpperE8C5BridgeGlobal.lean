module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5BridgeData
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Bridge

/-!
# FIVE-U package E8, part 87: the global weights of the comb, with the smooth bridge (step C5.3 (B2) applied)

`bridge_global`: for `ν_0` small, `K_δ ≥ K_min(ν_0)`, `C_I ≥ 2C_buf + 8` and `c` large (after `P`) there are a global `ScaleHyp` function `t`
(`t k = -u_k`) and two global `WeightHyp` functions (the SAME constant `C_0 = C_0(P_0)`):

* `w` (for the cells `n ≤ N_split`): `w k = ε_{k,u}²` EXACTLY for `n_0 < k ≤ N`, `2a_0 ≤ k`, and for `N < k ≤ 3N/2`
  `|w k - ε_{k,u}²| ≤ C_θ (c⁻¹ log c + N⁻²) t'(k)²`.  The mismatch is nonzero only beyond `N`;
* `v` (for the cells `n > N`): `|v k - ε_{k,u}²| ≤ C_θ c⁻¹ log c · t'(k)²` for `N < 2k`, `k ≤ 2N`
  (`v = w_sharp`, closeness `mid_close` on `(N/2, N]` and `high_close` on `(N, 2N]`).

`w` is `bridge_weight` applied to the exact mid weight and `v`, with `L = N √max(Q ε, N⁻²)`, `ε = c⁻¹ log c`.
Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign UpperE1 UpperE6 OuterStrip FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Comb

lemma bridgeC_ge {B C0 : ℝ} (hB : 0 < B) (hC : 0 ≤ C0) : C0 ≤ bridgeC B C0 := by
  unfold bridgeC
  have : 0 ≤ 25 / 16 * Real.exp C0 * B * (7 + 102 * C0 * Real.exp C0) := by positivity
  linarith only [this]

lemma bridgeK_nonneg {C0 : ℝ} (hC : 0 ≤ C0) : 0 ≤ bridgeK C0 := by
  unfold bridgeK; positivity

theorem bridge_globalOf (D : OuterStrip.UpperDatum) :
    ∃ a0 : ℝ, 1 ≤ a0 ∧ ∃ νs : ℝ, 0 < νs ∧ ∃ Km : ℝ → ℝ, ∀ P0 : CutoffParams, P0.ν0 ≤ νs →
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ P : UpperParams, P.toCutoffParams = P0 → Km P0.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI →
      ∃ Cθ c1 : ℝ, 0 ≤ Cθ ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
        ∃ t t1 t2 t3 : ℝ → ℝ, ScaleHyp t t1 t2 t3 C0 ∧
          (∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P0 c : ℝ) →
            t a = kappaComb * sigmaHatOf D.toOuterTipDatum P0 c (chiTildeOf D.toOuterTipDatum P0 c a)) ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P0 c → t k = -uSiteOf D.toOuterTipDatum P0 c k) ∧
          (∃ w w1 w2 : ℝ → ℝ, WeightHyp w w1 w2 C0 ∧
            (∀ k : ℕ, P.n0 < k → 2 * a0 ≤ (k : ℝ) → k ≤ Nsplit P0 c → w (k : ℝ) = epsUOf D P c k ^ 2) ∧
            ∀ k : ℕ, Nsplit P0 c < k → 2 * k ≤ 3 * Nsplit P0 c →
              |w (k : ℝ) - epsUOf D P c k ^ 2| ≤
                Cθ * (c ^ (-1 : ℝ) * Real.log c + 1 / (Nsplit P0 c : ℝ) ^ 2) * t1 (k : ℝ) ^ 2) ∧
          ∃ v v1 v2 : ℝ → ℝ, WeightHyp v v1 v2 C0 ∧
            (∀ k : ℕ, Nsplit P0 c < 2 * k → k ≤ 2 * Nsplit P0 c →
              |v (k : ℝ) - epsUOf D P c k ^ 2| ≤ Cθ * (c ^ (-1 : ℝ) * Real.log c) * t1 (k : ℝ) ^ 2) ∧
            ∀ k : ℕ, Nsplit P0 c < k → k ≤ 2 * Nsplit P0 c →
              |v (k : ℝ) - epsUOf D P c k ^ 2| ≤ Ch * (c ^ (-1 : ℝ) * Real.log c) * t1 (k : ℝ) ^ 2 := by
  obtain ⟨a0, ha0, νm, hνm, hmid⟩ := width_weight_midOf D
  obtain ⟨νc, hνc, Kmc, hmc⟩ := mid_closeOf D
  obtain ⟨B, hB, hbr⟩ := bridge_weight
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
  obtain ⟨c1y, hc1y, hy⟩ := xj1Of_two_thirds D.toOuterTipDatum P0 hν10
  obtain ⟨g, hg, hgN⟩ := etaSharpOf_N_bounds D.toOuterTipDatum P0 hν10
  set Css : ℝ := wrL Cs Cm C0c + wrL Cs Cm C0c ^ 2 with hCss
  set Cb : ℝ := max Cm Css with hCb
  have hCb0 : 0 ≤ Cb := hCm.trans (le_max_left _ _)
  have hCmb : Cm ≤ Cb := le_max_left _ _
  have hCsb : Css ≤ Cb := le_max_right _ _
  have hCf : Cb ≤ bridgeC B Cb := bridgeC_ge hB hCb0
  obtain ⟨Chc, hChc, hhcu⟩ := high_closeOf D P0 hν10
  refine ⟨bridgeC B Cb, hCb0.trans hCf, 4 * Chc, by positivity, fun P hP hKδ hCI => ?_⟩
  subst hP
  obtain ⟨Cmc, c1mc, hCmc, hc1mc, hmcc⟩ := hmc P hνc' hKδ hCI
  obtain ⟨c1hc, hc1hc, hhc⟩ := hhcu P rfl
  obtain ⟨c1g, hc1g, hgc⟩ := hgN P rfl
  set Cwm : ℝ := 4 * max Cmc Chc with hCwm
  have hCwm0 : 0 ≤ Cwm := by
    have : 0 ≤ max Cmc Chc := hCmc.trans (le_max_left _ _)
    positivity
  set Q : ℝ := 9 * Cwm * Real.exp (2 * Cm) / (4 * g) with hQ
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hKb := bridgeK_nonneg hCb0
  set Cθ : ℝ := 4 * bridgeK Cb * Real.exp (2 * Cm) * (Q + 1) + Cwm with hCθ
  have hCθ0 : 0 ≤ Cθ := by rw [hCθ]; positivity
  obtain ⟨cq, hcq, hq⟩ := ell_le_eps (show 0 < 1 / (32 * (Q + 1)) by positivity)
  refine ⟨Cθ, max (max (max (max c1m c1s) (max c1c c1e)) (max (max c1x c1y) (max c1mc c1hc)))
    (max (max c1g cq) (max (12 / P.ν0) (max (8 * a0 / P.ν0) (4 * ((P.n0 : ℝ) + 1) / P.ν0)))), hCθ0,
    le_trans hc1m ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))),
    fun c hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hcm', hcs'⟩, hcc', hce'⟩, ⟨hcx', hcy'⟩, hcmc', hchc⟩, ⟨hcg, hcq'⟩, hc12, hc8a, hc4n⟩ := hc
  have hc0 : 0 < c := by
    have : 0 < 12 / P.ν0 := by positivity
    linarith
  have hcN : 2 / P.ν0 ≤ c := by
    have : 2 / P.ν0 ≤ 12 / P.ν0 := div_le_div_of_nonneg_right (by norm_num) hν0.le
    linarith
  have hν12 : 12 ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hc12; linarith
  have hν8a : 8 * a0 ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hc8a; linarith
  have hν4n : 4 * ((P.n0 : ℝ) + 1) ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hc4n; linarith
  obtain ⟨t, t1, t2, t3, hS, hts1, hts2, hw⟩ := hcm c hcm'
  have hsc := hcs c hcc'
  obtain ⟨V, V1, V2, hV, hVa⟩ := hs P rfl c hcs'
  obtain ⟨ws, ws1, ws2, hWs, hWsa⟩ := weight_ratio_sq hS hsc hV
  obtain ⟨wm, wm1, wm2, hWm, hwmk⟩ := hw P rfl
  set Nn : ℕ := Nsplit P.toCutoffParams c with hNn
  have hNge := nsplit_ge P.toCutoffParams hcN
  have hNle : (Nn : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hN6 : (6 : ℝ) ≤ Nn := by linarith only [hNge.2, hν12]
  have hN0 : (0 : ℝ) < Nn := by linarith only [hN6]
  have hkq : ∀ k : ℕ, Nn < 2 * k → P.ν0 * c / 4 ≤ (k : ℝ) := fun k hk => by
    have : (Nn : ℝ) < 2 * k := by exact_mod_cast hk
    linarith only [this, hNge.2]
  have hkn0 : ∀ k : ℕ, Nn < 2 * k → P.n0 < k ∧ 2 * a0 ≤ (k : ℝ) := fun k hk => by
    have h := hkq k hk
    refine ⟨?_, by linarith only [h, hν8a]⟩
    have : (P.n0 : ℝ) < k := by linarith only [h, hν4n]
    exact_mod_cast this
  have hk2 : ∀ k : ℕ, Nn < 2 * k → 2 ≤ k := fun k hk => by
    have : (6 : ℝ) < 2 * k := by
      have : (Nn : ℝ) < 2 * k := by exact_mod_cast hk
      linarith only [this, hN6]
    have : (2 : ℝ) ≤ k := by linarith only [this]
    exact_mod_cast this
  have hxd : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nn →
      epsUOf D P c k = t1 (k : ℝ) / deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ) *
        (etaOf D P c k * xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ)) := fun k hk2 hk =>
    he c hce' t t1 t2 t3 Cm hS hts1 P rfl k hk2 hk
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ → ℝ, ∀ a,
      ρ a = (t1 a / deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) a) ^ 2 *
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
  have hρle : ∀ k : ℕ, Nn < 2 * k → k ≤ 2 * Nn → ρ (k : ℝ) ≤ 4 * t1 (k : ℝ) ^ 2 := fun k hk hk2N => by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by have := hk2 k hk; omega : 1 ≤ k)
    have hkc : (k : ℝ) ≤ 2 * (Nn : ℝ) := by exact_mod_cast hk2N
    obtain ⟨hxp, hxl⟩ := hx c hcx' (k : ℝ) (hkq k hk) hkc
    have hχ := hsc.pos (k : ℝ) hk1
    have hq : xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) /
        deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hχ]; linarith only [hxl]
    have e : ρ (k : ℝ) = t1 (k : ℝ) ^ 2 *
        (xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) /
          deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ)) ^ 2 := by
      rw [hρdef]; field_simp
    rw [e]
    have h0 : 0 ≤ xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) /
        deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ) := by positivity
    have : (xj1Of D.toOuterStripDatum P.toCutoffParams c (k : ℝ) /
        deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (k : ℝ)) ^ 2 ≤ 4 := by
      nlinarith only [hq, h0]
    nlinarith only [this, sq_nonneg (t1 (k : ℝ))]
  have hwsc : ∀ k : ℕ, Nn < 2 * k → k ≤ 2 * Nn →
      |ws (k : ℝ) - epsUOf D P c k ^ 2| ≤ Cwm * (c ^ (-1 : ℝ) * Real.log c) * t1 (k : ℝ) ^ 2 := fun k hk hk2N => by
    have hk2' := hk2 k hk
    have hk1n : 1 ≤ k := by omega
    have hdiff : ws (k : ℝ) - epsUOf D P c k ^ 2 = ρ (k : ℝ) * (etaSharpOf D.toOuterTipDatum P c (k : ℝ) ^ 2 - etaOf D P c k ^ 2) := by
      rw [hwsk k hk1n, hxd k hk2' hk2N, hρdef]; ring
    have hbd : ∀ C : ℝ, 0 ≤ C → C ≤ max Cmc Chc →
        ρ (k : ℝ) * (C * (c ^ (-1 : ℝ) * Real.log c)) ≤ Cwm * (c ^ (-1 : ℝ) * Real.log c) * t1 (k : ℝ) ^ 2 :=
      fun C hC hCm' => by
        have h1 := mul_le_mul (hρle k hk hk2N) (mul_le_mul_of_nonneg_right hCm' hℓ0) (by positivity) (by positivity)
        rw [hCwm]
        nlinarith only [h1]
    rw [hdiff, abs_mul, abs_of_nonneg (hρ0 _)]
    by_cases hB' : k ≤ Nn
    · have hclose : |etaSharpOf D.toOuterTipDatum P c (k : ℝ) ^ 2 - etaOf D P c k ^ 2| ≤ Cmc * (c ^ (-1 : ℝ) * Real.log c) := by
        obtain ⟨hcl1, -, -, -⟩ := hmcc c hcmc'
        rw [abs_sub_comm]; exact (hcl1 k hk hB').2
      exact (mul_le_mul_of_nonneg_left hclose (hρ0 _)).trans (hbd Cmc hCmc (le_max_left _ _))
    · push Not at hB'
      have hclose : |etaSharpOf D.toOuterTipDatum P c (k : ℝ) ^ 2 - etaOf D P c k ^ 2| ≤ Chc * (c ^ (-1 : ℝ) * Real.log c) := by
        rw [abs_sub_comm]; exact hhc c hchc k hB' hk2N
      exact (mul_le_mul_of_nonneg_left hclose (hρ0 _)).trans (hbd Chc hChc (le_max_right _ _))
  have hN1 : (1 : ℝ) ≤ Nn := by linarith only [hN6]
  have hN1n : 1 ≤ Nn := by exact_mod_cast hN1
  have hNN : Nn < 2 * Nn := by omega
  have hNa0 : P.n0 < Nn ∧ 2 * a0 ≤ (Nn : ℝ) := hkn0 Nn hNN
  obtain ⟨hcl1, hpos, hle1, hle2⟩ := hmcc c hcmc'
  have ht1N := hS.pos (Nn : ℝ) hN1
  have hχN := hsc.pos (Nn : ℝ) hN1
  have hxN3 := hy c hcy' (Nn : ℝ) (hkq Nn hNN) (by linarith only [hN1])
  have hρN : 4 / 9 * t1 (Nn : ℝ) ^ 2 ≤ ρ (Nn : ℝ) := by
    have hq : 2 / 3 ≤ xj1Of D.toOuterStripDatum P.toCutoffParams c (Nn : ℝ) /
        deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (Nn : ℝ) := by
      rw [le_div_iff₀ hχN]; linarith only [hxN3]
    have e : ρ (Nn : ℝ) = t1 (Nn : ℝ) ^ 2 *
        (xj1Of D.toOuterStripDatum P.toCutoffParams c (Nn : ℝ) /
          deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (Nn : ℝ)) ^ 2 := by
      rw [hρdef]; field_simp
    rw [e]
    have : (2 / 3 : ℝ) ^ 2 ≤ (xj1Of D.toOuterStripDatum P.toCutoffParams c (Nn : ℝ) /
        deriv (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) (Nn : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hq 2
    nlinarith only [this, sq_nonneg (t1 (Nn : ℝ))]
  have hρNu : ρ (Nn : ℝ) ≤ 4 * t1 (Nn : ℝ) ^ 2 := hρle Nn hNN (by omega)
  obtain ⟨hgl, hgu⟩ := hgc c hcg
  set W0 : ℝ := ws (Nn : ℝ) with hW0
  have hW0e : W0 = ρ (Nn : ℝ) * etaSharpOf D.toOuterTipDatum P c (Nn : ℝ) ^ 2 := hwsk Nn hN1n
  have hW0l : 4 / 9 * g * t1 (Nn : ℝ) ^ 2 ≤ W0 := by
    rw [hW0e]
    have h1 := mul_le_mul hρN hgl hg.le (hρ0 _)
    nlinarith only [h1]
  have hW0u : W0 ≤ 4 * t1 (Nn : ℝ) ^ 2 := by
    rw [hW0e]
    have h1 := mul_le_mul hρNu hgu (by positivity) (by positivity)
    nlinarith only [h1]
  have hW0pos : 0 < W0 := hWs.pos _ hN1
  have hwmN : wm (Nn : ℝ) = ρ (Nn : ℝ) * etaOf D P c Nn ^ 2 := by
    rw [hwmk Nn hNa0.1 hNa0.2 le_rfl, hxd Nn (hk2 Nn hNN) (by omega), hρdef]; ring
  have hr1 : ws (Nn : ℝ) ≤ wm (Nn : ℝ) := by
    rw [hwmN, hwsk Nn hN1n]; exact mul_le_mul_of_nonneg_left hle1 (hρ0 _)
  have hr2 : wm (Nn : ℝ) ≤ 2 * ws (Nn : ℝ) := by
    rw [hwmN, hwsk Nn hN1n]
    have := mul_le_mul_of_nonneg_left hle2 (hρ0 (Nn : ℝ))
    linarith only [this]
  have hqc := hq c hcq'
  generalize heps : c ^ (-1 : ℝ) * Real.log c = eps at hℓ0 hwsc hqc ⊢
  have hQeps : Q * eps ≤ 1 / 32 := by
    have h := hqc
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith only [h, hℓ0]
  set r : ℝ := max (Q * eps) (1 / (Nn : ℝ) ^ 2) with hr
  have hrN : 1 / (Nn : ℝ) ^ 2 ≤ r := le_max_right _ _
  have hrQ : Q * eps ≤ r := le_max_left _ _
  have hr32 : r ≤ 1 / 32 := by
    refine max_le hQeps ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hN6]
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hrN
  set L : ℝ := (Nn : ℝ) * Real.sqrt r with hL
  have hL2 : L ^ 2 = (Nn : ℝ) ^ 2 * r := by
    rw [hL, mul_pow, Real.sq_sqrt hr0.le]
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hL1 : 1 ≤ L := by
    have h1 : 1 ≤ (Nn : ℝ) ^ 2 * r := by
      have := mul_le_mul_of_nonneg_left hrN (by positivity : (0 : ℝ) ≤ (Nn : ℝ) ^ 2)
      have e : (Nn : ℝ) ^ 2 * (1 / (Nn : ℝ) ^ 2) = 1 := by field_simp
      linarith only [this, e]
    nlinarith only [h1, hL2, hL0]
  have hL4 : 4 * L < (Nn : ℝ) := by
    have hs : Real.sqrt r < 1 / 4 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith only [hr32]
    rw [hL]; nlinarith only [hs, hN0]
  have hLW : L ^ 2 * ws (Nn : ℝ) / (Nn : ℝ) ^ 2 = r * W0 := by
    rw [hL2, ← hW0]; field_simp
  have hint : ∀ k : ℕ, (Nn : ℝ) < 2 * k → k ≤ Nn → |wm (k : ℝ) - ws (k : ℝ)| ≤ L ^ 2 * ws (Nn : ℝ) / (Nn : ℝ) ^ 2 := by
    intro k hk hkN
    have hk' : Nn < 2 * k := by exact_mod_cast hk
    obtain ⟨hk1, hk2'⟩ := hkn0 k hk'
    rw [hLW, hwmk k hk1 hk2' (by exact_mod_cast hkN), abs_sub_comm]
    refine (hwsc k hk' (by omega)).trans ?_
    have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast (by have := hk2 k hk'; omega : 1 ≤ k)
    have hkd : |(k : ℝ) - Nn| ≤ (Nn : ℝ) / 2 := by
      have : (k : ℝ) ≤ Nn := by exact_mod_cast hkN
      rw [abs_le]; constructor <;> linarith only [hk, this]
    obtain ⟨-, hkup⟩ := hS.s1_ratio (n := (Nn : ℝ)) (by linarith only [hN6]) hkd
    have ht1k0 := hS.pos (k : ℝ) hk1r
    have hsq : t1 (k : ℝ) ^ 2 ≤ Real.exp (2 * Cm) * t1 (Nn : ℝ) ^ 2 := by
      have e : Real.exp (2 * Cm) = Real.exp Cm ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [e, ← mul_pow]
      exact pow_le_pow_left₀ ht1k0.le hkup 2
    have hteN : t1 (Nn : ℝ) ^ 2 ≤ 9 / (4 * g) * W0 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith only [hW0l]
    have h1 := mul_le_mul_of_nonneg_left (hsq.trans (mul_le_mul_of_nonneg_left hteN (Real.exp_pos _).le))
      (mul_nonneg hCwm0 hℓ0)
    have e2 : Cwm * eps * (Real.exp (2 * Cm) * (9 / (4 * g) * W0)) = Q * eps * W0 := by
      rw [hQ]; field_simp
    have h3 : Q * eps * W0 ≤ r * W0 := mul_le_mul_of_nonneg_right hrQ hW0pos.le
    linarith only [h1, e2, h3]
  obtain ⟨w, w1, w2, hwh, hweq, hwcl⟩ := hbr wm wm1 wm2 ws ws1 ws2 Cb L Nn
    (weightHyp_mono hWm hCmb) (weightHyp_mono hWs hCsb) hr1 hr2 hL1 hL4 hint
  refine ⟨t, t1, t2, t3, scaleHyp_mono hS (hCmb.trans hCf), hts1, hts2,
    ⟨w, w1, w2, hwh, fun k hn hk2a hkN => ?_, fun k hkN hk32 => ?_⟩,
    ws, ws1, ws2, weightHyp_mono hWs (hCsb.trans hCf), fun k hk hk2N => ?_, fun k hk hk2N => ?_⟩
  · rw [hweq (k : ℝ) (by exact_mod_cast hkN)]
    exact hwmk k hn hk2a (by exact_mod_cast hkN)
  · have hk2N : k ≤ 2 * Nn := by omega
    have hk' : Nn < 2 * k := by omega
    have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast (by have := hk2 k hk'; omega : 1 ≤ k)
    have hkN' : (Nn : ℝ) ≤ k := by exact_mod_cast hkN.le
    have hk32' : 2 * (k : ℝ) ≤ 3 * Nn := by exact_mod_cast hk32
    have h1 := hwcl (k : ℝ) hkN'
    rw [hLW] at h1
    have hkd : |(k : ℝ) - Nn| ≤ (Nn : ℝ) / 2 := by
      rw [abs_le]; constructor <;> linarith only [hkN', hk32']
    obtain ⟨hklo, -⟩ := hS.s1_ratio (n := (Nn : ℝ)) (by linarith only [hN6]) hkd
    have ht1k0 := hS.pos (k : ℝ) hk1r
    have ht1N0 := hS.pos (Nn : ℝ) hN1
    have hsq : t1 (Nn : ℝ) ^ 2 ≤ Real.exp (2 * Cm) * t1 (k : ℝ) ^ 2 := by
      have e : Real.exp (2 * Cm) = Real.exp Cm ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      have h0 : t1 (Nn : ℝ) ≤ Real.exp Cm * t1 (k : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hklo (Real.exp_pos Cm).le
        have hee : Real.exp Cm * Real.exp (-Cm) = 1 := by rw [← Real.exp_add]; simp
        calc t1 (Nn : ℝ) = Real.exp Cm * (Real.exp (-Cm) * t1 (Nn : ℝ)) := by
              rw [← mul_assoc, hee, one_mul]
          _ ≤ _ := h
      rw [e, ← mul_pow]
      exact pow_le_pow_left₀ ht1N0.le h0 2
    have hwsk' := hwsc k hk' hk2N
    have hrle : r ≤ Q * eps + 1 / (Nn : ℝ) ^ 2 := by
      refine max_le (by have : 0 ≤ 1 / (Nn : ℝ) ^ 2 := by positivity
                        linarith only [this]) (by have : 0 ≤ Q * eps := mul_nonneg hQ0 hℓ0
                                                  linarith only [this])
    have hrW : r * W0 ≤ (Q * eps + 1 / (Nn : ℝ) ^ 2) * (4 * Real.exp (2 * Cm) * t1 (k : ℝ) ^ 2) := by
      refine mul_le_mul hrle (hW0u.trans ?_) hW0pos.le (by positivity)
      nlinarith only [hsq]
    have hbr' : |w (k : ℝ) - epsUOf D P c k ^ 2| ≤ |w (k : ℝ) - ws (k : ℝ)| + |ws (k : ℝ) - epsUOf D P c k ^ 2| := by
      have := abs_add_le (w (k : ℝ) - ws (k : ℝ)) (ws (k : ℝ) - epsUOf D P c k ^ 2)
      rwa [sub_add_sub_cancel] at this
    have hK1 : bridgeK Cb * (r * W0) ≤ bridgeK Cb * ((Q * eps + 1 / (Nn : ℝ) ^ 2) *
        (4 * Real.exp (2 * Cm) * t1 (k : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hrW hKb
    have hQ1 : Q * eps + 1 / (Nn : ℝ) ^ 2 ≤ (Q + 1) * (eps + 1 / (Nn : ℝ) ^ 2) := by
      have h0 : 0 ≤ 1 / (Nn : ℝ) ^ 2 := by positivity
      nlinarith only [hQ0, hℓ0, h0, mul_nonneg hQ0 h0]
    have hK2 : bridgeK Cb * ((Q * eps + 1 / (Nn : ℝ) ^ 2) * (4 * Real.exp (2 * Cm) * t1 (k : ℝ) ^ 2)) ≤
        4 * bridgeK Cb * Real.exp (2 * Cm) * (Q + 1) * (eps + 1 / (Nn : ℝ) ^ 2) * t1 (k : ℝ) ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hQ1 (by positivity : 0 ≤ bridgeK Cb * (4 * Real.exp (2 * Cm) * t1 (k : ℝ) ^ 2))
      nlinarith only [h]
    have hK3 : Cwm * eps * t1 (k : ℝ) ^ 2 ≤ Cwm * (eps + 1 / (Nn : ℝ) ^ 2) * t1 (k : ℝ) ^ 2 := by
      have h0 : 0 ≤ 1 / (Nn : ℝ) ^ 2 := by positivity
      have := mul_nonneg hCwm0 h0
      nlinarith only [this, sq_nonneg (t1 (k : ℝ))]
    have hfin : Cθ * (eps + 1 / (Nn : ℝ) ^ 2) * t1 (k : ℝ) ^ 2 =
        4 * bridgeK Cb * Real.exp (2 * Cm) * (Q + 1) * (eps + 1 / (Nn : ℝ) ^ 2) * t1 (k : ℝ) ^ 2 +
          Cwm * (eps + 1 / (Nn : ℝ) ^ 2) * t1 (k : ℝ) ^ 2 := by
      rw [hCθ]; ring
    rw [hfin]
    linarith only [hbr', h1, hK1, hK2, hK3, hwsk']
  · refine (hwsc k hk hk2N).trans ?_
    have : Cwm ≤ Cθ := by
      have h0 : 0 ≤ 4 * bridgeK Cb * Real.exp (2 * Cm) * (Q + 1) := by positivity
      rw [hCθ]; linarith only [h0]
    have h2 := mul_le_mul_of_nonneg_right this hℓ0
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  · have hk' : Nn < 2 * k := by omega
    have hk2' := hk2 k hk'
    have hk1n : 1 ≤ k := by omega
    have hdiff : ws (k : ℝ) - epsUOf D P c k ^ 2 =
        ρ (k : ℝ) * (etaSharpOf D.toOuterTipDatum P c (k : ℝ) ^ 2 - etaOf D P c k ^ 2) := by
      rw [hwsk k hk1n, hxd k hk2' hk2N, hρdef]; ring
    have hclose : |etaSharpOf D.toOuterTipDatum P c (k : ℝ) ^ 2 - etaOf D P c k ^ 2| ≤ Chc * eps := by
      rw [abs_sub_comm, ← heps]; exact hhc c hchc k hk hk2N
    rw [hdiff, abs_mul, abs_of_nonneg (hρ0 _)]
    have h1 := mul_le_mul (hρle k hk' hk2N) hclose (abs_nonneg _) (by positivity)
    have h3 : 4 * t1 (k : ℝ) ^ 2 * (Chc * eps) = 4 * Chc * eps * t1 (k : ℝ) ^ 2 := by ring
    linarith only [h1, h3]

theorem bridge_global : ∃ a0 : ℝ, 1 ≤ a0 ∧ ∃ νs : ℝ, 0 < νs ∧ ∃ Km : ℝ → ℝ, ∀ P0 : CutoffParams, P0.ν0 ≤ νs →
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ P : UpperParams, P.toCutoffParams = P0 → Km P0.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI →
      ∃ Cθ c1 : ℝ, 0 ≤ Cθ ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
        ∃ t t1 t2 t3 : ℝ → ℝ, ScaleHyp t t1 t2 t3 C0 ∧
          (∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P0 c : ℝ) → t a = kappaComb * sigmaHat P0 c (chiTilde P0 c a)) ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P0 c → t k = -uSite P0 c k) ∧
          (∃ w w1 w2 : ℝ → ℝ, WeightHyp w w1 w2 C0 ∧
            (∀ k : ℕ, P.n0 < k → 2 * a0 ≤ (k : ℝ) → k ≤ Nsplit P0 c → w (k : ℝ) = epsU P c k ^ 2) ∧
            ∀ k : ℕ, Nsplit P0 c < k → 2 * k ≤ 3 * Nsplit P0 c →
              |w (k : ℝ) - epsU P c k ^ 2| ≤
                Cθ * (c ^ (-1 : ℝ) * Real.log c + 1 / (Nsplit P0 c : ℝ) ^ 2) * t1 (k : ℝ) ^ 2) ∧
          ∃ v v1 v2 : ℝ → ℝ, WeightHyp v v1 v2 C0 ∧
            (∀ k : ℕ, Nsplit P0 c < 2 * k → k ≤ 2 * Nsplit P0 c →
              |v (k : ℝ) - epsU P c k ^ 2| ≤ Cθ * (c ^ (-1 : ℝ) * Real.log c) * t1 (k : ℝ) ^ 2) ∧
            ∀ k : ℕ, Nsplit P0 c < k → k ≤ 2 * Nsplit P0 c →
              |v (k : ℝ) - epsU P c k ^ 2| ≤ Ch * (c ^ (-1 : ℝ) * Real.log c) * t1 (k : ℝ) ^ 2 := by
  obtain ⟨a0, ha0, νm, hνm, hmid⟩ := width_weight_mid
  obtain ⟨νc, hνc, Kmc, hmc⟩ := mid_close
  obtain ⟨B, hB, hbr⟩ := bridge_weight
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
  obtain ⟨c1x, hc1x, hx0⟩ := xj1Of_le_two_mul virasoroOuterTipDatum P0 hν10
  have hx : ∀ c : ℝ, c1x ≤ c → ∀ a : ℝ, P0.ν0 * c / 4 ≤ a → a ≤ 2 * (Nsplit P0 c : ℝ) →
      0 < xj1 P0 c a ∧ xj1 P0 c a ≤ 2 * deriv (chiTilde P0 c) a := by
    intro c hc a ha ha2
    have hc0 : 0 < c := lt_of_lt_of_le one_pos (hc1x.trans hc)
    have e : chiTildeOf virasoroOuterTipDatum P0 c = chiTilde P0 c :=
      funext fun b => UpperE6.chiTildeOf_virasoro_pos P0 hc0 b
    have h := hx0 c hc a ha ha2
    rw [e] at h
    exact h
  obtain ⟨c1y, hc1y, hy⟩ := xj1_two_thirds P0 hν10
  obtain ⟨g, hg, hgN⟩ := etaSharp_N_bounds P0 hν10
  set Css : ℝ := wrL Cs Cm C0c + wrL Cs Cm C0c ^ 2 with hCss
  set Cb : ℝ := max Cm Css with hCb
  have hCb0 : 0 ≤ Cb := hCm.trans (le_max_left _ _)
  have hCmb : Cm ≤ Cb := le_max_left _ _
  have hCsb : Css ≤ Cb := le_max_right _ _
  have hCf : Cb ≤ bridgeC B Cb := bridgeC_ge hB hCb0
  obtain ⟨Chc, hChc, hhcu⟩ := high_close P0 hν10
  refine ⟨bridgeC B Cb, hCb0.trans hCf, 4 * Chc, by positivity, fun P hP hKδ hCI => ?_⟩
  subst hP
  obtain ⟨Cmc, c1mc, hCmc, hc1mc, hmcc⟩ := hmc P hνc' hKδ hCI
  obtain ⟨c1hc, hc1hc, hhc⟩ := hhcu P rfl
  obtain ⟨c1g, hc1g, hgc⟩ := hgN P rfl
  set Cwm : ℝ := 4 * max Cmc Chc with hCwm
  have hCwm0 : 0 ≤ Cwm := by
    have : 0 ≤ max Cmc Chc := hCmc.trans (le_max_left _ _)
    positivity
  set Q : ℝ := 9 * Cwm * Real.exp (2 * Cm) / (4 * g) with hQ
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hKb := bridgeK_nonneg hCb0
  set Cθ : ℝ := 4 * bridgeK Cb * Real.exp (2 * Cm) * (Q + 1) + Cwm with hCθ
  have hCθ0 : 0 ≤ Cθ := by rw [hCθ]; positivity
  obtain ⟨cq, hcq, hq⟩ := ell_le_eps (show 0 < 1 / (32 * (Q + 1)) by positivity)
  refine ⟨Cθ, max (max (max (max c1m c1s) (max c1c c1e)) (max (max c1x c1y) (max c1mc c1hc)))
    (max (max c1g cq) (max (12 / P.ν0) (max (8 * a0 / P.ν0) (4 * ((P.n0 : ℝ) + 1) / P.ν0)))), hCθ0,
    le_trans hc1m ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))),
    fun c hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hcm', hcs'⟩, hcc', hce'⟩, ⟨hcx', hcy'⟩, hcmc', hchc⟩, ⟨hcg, hcq'⟩, hc12, hc8a, hc4n⟩ := hc
  have hc0 : 0 < c := by
    have : 0 < 12 / P.ν0 := by positivity
    linarith
  have hcN : 2 / P.ν0 ≤ c := by
    have : 2 / P.ν0 ≤ 12 / P.ν0 := div_le_div_of_nonneg_right (by norm_num) hν0.le
    linarith
  have hν12 : 12 ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hc12; linarith
  have hν8a : 8 * a0 ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hc8a; linarith
  have hν4n : 4 * ((P.n0 : ℝ) + 1) ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hc4n; linarith
  obtain ⟨t, t1, t2, t3, hS, hts1, hts2, hw⟩ := hcm c hcm'
  have hsc := hcs c hcc'
  obtain ⟨V, V1, V2, hV, hVa⟩ := hs P rfl c hcs'
  obtain ⟨ws, ws1, ws2, hWs, hWsa⟩ := weight_ratio_sq hS hsc hV
  obtain ⟨wm, wm1, wm2, hWm, hwmk⟩ := hw P rfl
  set Nn : ℕ := Nsplit P.toCutoffParams c with hNn
  have hNge := nsplit_ge P.toCutoffParams hcN
  have hNle : (Nn : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hN6 : (6 : ℝ) ≤ Nn := by linarith only [hNge.2, hν12]
  have hN0 : (0 : ℝ) < Nn := by linarith only [hN6]
  -- the size facts for `k` in the range `N < 2k`
  have hkq : ∀ k : ℕ, Nn < 2 * k → P.ν0 * c / 4 ≤ (k : ℝ) := fun k hk => by
    have : (Nn : ℝ) < 2 * k := by exact_mod_cast hk
    linarith only [this, hNge.2]
  have hkn0 : ∀ k : ℕ, Nn < 2 * k → P.n0 < k ∧ 2 * a0 ≤ (k : ℝ) := fun k hk => by
    have h := hkq k hk
    refine ⟨?_, by linarith only [h, hν8a]⟩
    have : (P.n0 : ℝ) < k := by linarith only [h, hν4n]
    exact_mod_cast this
  have hk2 : ∀ k : ℕ, Nn < 2 * k → 2 ≤ k := fun k hk => by
    have : (6 : ℝ) < 2 * k := by
      have : (Nn : ℝ) < 2 * k := by exact_mod_cast hk
      linarith only [this, hN6]
    have : (2 : ℝ) ≤ k := by linarith only [this]
    exact_mod_cast this
  have hxd : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nn → epsU P c k = t1 (k : ℝ) / deriv (chiTilde P.toCutoffParams c) (k : ℝ) *
      (eta P c k * xj1 P.toCutoffParams c (k : ℝ)) := fun k hk2 hk =>
    he c hce' t t1 t2 t3 Cm hS hts1 P rfl k hk2 hk
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ → ℝ, ∀ a, ρ a = (t1 a / deriv (chiTilde P.toCutoffParams c) a) ^ 2 *
      xj1 P.toCutoffParams c a ^ 2 := ⟨_, fun _ => rfl⟩
  have hwsk : ∀ k : ℕ, 1 ≤ k → ws (k : ℝ) = ρ (k : ℝ) * etaSharp P c (k : ℝ) ^ 2 := fun k hk => by
    rw [hWsa (k : ℝ) (by exact_mod_cast hk), hVa (k : ℝ) (by exact_mod_cast hk), hρdef]; ring
  have hρ0 : ∀ a : ℝ, 0 ≤ ρ a := fun a => by rw [hρdef]; positivity
  have hℓ0 : 0 ≤ c ^ (-1 : ℝ) * Real.log c := by
    have hc1 : 1 ≤ c := by
      have : 1 ≤ 12 / P.ν0 := by rw [le_div_iff₀ hν0]; linarith only [hν0, P.ν0_lt_one]
      linarith
    have := Real.log_nonneg hc1
    have := Real.rpow_pos_of_pos hc0 (-1 : ℝ)
    positivity
  -- `ρ_k ≤ 4 t'(k)²`
  have hρle : ∀ k : ℕ, Nn < 2 * k → k ≤ 2 * Nn → ρ (k : ℝ) ≤ 4 * t1 (k : ℝ) ^ 2 := fun k hk hk2N => by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by have := hk2 k hk; omega : 1 ≤ k)
    have hkc : (k : ℝ) ≤ 2 * (Nn : ℝ) := by exact_mod_cast hk2N
    obtain ⟨hxp, hxl⟩ := hx c hcx' (k : ℝ) (hkq k hk) hkc
    have hχ := hsc.pos (k : ℝ) hk1
    have hq : xj1 P.toCutoffParams c (k : ℝ) / deriv (chiTilde P.toCutoffParams c) (k : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hχ]; linarith only [hxl]
    have e : ρ (k : ℝ) = t1 (k : ℝ) ^ 2 *
        (xj1 P.toCutoffParams c (k : ℝ) / deriv (chiTilde P.toCutoffParams c) (k : ℝ)) ^ 2 := by
      rw [hρdef]; field_simp
    rw [e]
    have h0 : 0 ≤ xj1 P.toCutoffParams c (k : ℝ) / deriv (chiTilde P.toCutoffParams c) (k : ℝ) := by positivity
    have : (xj1 P.toCutoffParams c (k : ℝ) / deriv (chiTilde P.toCutoffParams c) (k : ℝ)) ^ 2 ≤ 4 := by
      nlinarith only [hq, h0]
    nlinarith only [this, sq_nonneg (t1 (k : ℝ))]
  -- closeness of `w_sharp` to `ε_u²` on `N < 2k, k ≤ 2N`
  have hwsc : ∀ k : ℕ, Nn < 2 * k → k ≤ 2 * Nn →
      |ws (k : ℝ) - epsU P c k ^ 2| ≤ Cwm * (c ^ (-1 : ℝ) * Real.log c) * t1 (k : ℝ) ^ 2 := fun k hk hk2N => by
    have hk2' := hk2 k hk
    have hk1n : 1 ≤ k := by omega
    have hdiff : ws (k : ℝ) - epsU P c k ^ 2 = ρ (k : ℝ) * (etaSharp P c (k : ℝ) ^ 2 - eta P c k ^ 2) := by
      rw [hwsk k hk1n, hxd k hk2' hk2N, hρdef]; ring
    have hbd : ∀ C : ℝ, 0 ≤ C → C ≤ max Cmc Chc →
        ρ (k : ℝ) * (C * (c ^ (-1 : ℝ) * Real.log c)) ≤ Cwm * (c ^ (-1 : ℝ) * Real.log c) * t1 (k : ℝ) ^ 2 :=
      fun C hC hCm' => by
        have h1 := mul_le_mul (hρle k hk hk2N) (mul_le_mul_of_nonneg_right hCm' hℓ0) (by positivity) (by positivity)
        rw [hCwm]
        nlinarith only [h1]
    rw [hdiff, abs_mul, abs_of_nonneg (hρ0 _)]
    by_cases hB' : k ≤ Nn
    · have hclose : |etaSharp P c (k : ℝ) ^ 2 - eta P c k ^ 2| ≤ Cmc * (c ^ (-1 : ℝ) * Real.log c) := by
        obtain ⟨hcl1, -, -, -⟩ := hmcc c hcmc'
        rw [abs_sub_comm]; exact (hcl1 k hk hB').2
      exact (mul_le_mul_of_nonneg_left hclose (hρ0 _)).trans (hbd Cmc hCmc (le_max_left _ _))
    · push Not at hB'
      have hclose : |etaSharp P c (k : ℝ) ^ 2 - eta P c k ^ 2| ≤ Chc * (c ^ (-1 : ℝ) * Real.log c) := by
        rw [abs_sub_comm]; exact hhc c hchc k hB' hk2N
      exact (mul_le_mul_of_nonneg_left hclose (hρ0 _)).trans (hbd Chc hChc (le_max_right _ _))
  -- the point `k = N`
  have hN1 : (1 : ℝ) ≤ Nn := by linarith only [hN6]
  have hN1n : 1 ≤ Nn := by exact_mod_cast hN1
  have hNN : Nn < 2 * Nn := by omega
  have hNa0 : P.n0 < Nn ∧ 2 * a0 ≤ (Nn : ℝ) := by
    have := hkn0 Nn hNN
    exact this
  obtain ⟨hcl1, hpos, hle1, hle2⟩ := hmcc c hcmc'
  have ht1N := hS.pos (Nn : ℝ) hN1
  have hχN := hsc.pos (Nn : ℝ) hN1
  have hxN3 := hy c hcy' (Nn : ℝ) (hkq Nn hNN) (by linarith only [hN1])
  have hρN : 4 / 9 * t1 (Nn : ℝ) ^ 2 ≤ ρ (Nn : ℝ) := by
    have hq : 2 / 3 ≤ xj1 P.toCutoffParams c (Nn : ℝ) / deriv (chiTilde P.toCutoffParams c) (Nn : ℝ) := by
      rw [le_div_iff₀ hχN]; linarith only [hxN3]
    have e : ρ (Nn : ℝ) = t1 (Nn : ℝ) ^ 2 *
        (xj1 P.toCutoffParams c (Nn : ℝ) / deriv (chiTilde P.toCutoffParams c) (Nn : ℝ)) ^ 2 := by
      rw [hρdef]; field_simp
    rw [e]
    have : (2 / 3 : ℝ) ^ 2 ≤ (xj1 P.toCutoffParams c (Nn : ℝ) / deriv (chiTilde P.toCutoffParams c) (Nn : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hq 2
    nlinarith only [this, sq_nonneg (t1 (Nn : ℝ))]
  have hρNu : ρ (Nn : ℝ) ≤ 4 * t1 (Nn : ℝ) ^ 2 := hρle Nn hNN (by omega)
  obtain ⟨hgl, hgu⟩ := hgc c hcg
  set W0 : ℝ := ws (Nn : ℝ) with hW0
  have hW0e : W0 = ρ (Nn : ℝ) * etaSharp P c (Nn : ℝ) ^ 2 := hwsk Nn hN1n
  have hW0l : 4 / 9 * g * t1 (Nn : ℝ) ^ 2 ≤ W0 := by
    rw [hW0e]
    have h1 := mul_le_mul hρN hgl hg.le (hρ0 _)
    nlinarith only [h1]
  have hW0u : W0 ≤ 4 * t1 (Nn : ℝ) ^ 2 := by
    rw [hW0e]
    have h1 := mul_le_mul hρNu hgu (by positivity) (by positivity)
    nlinarith only [h1]
  have hW0pos : 0 < W0 := hWs.pos _ hN1
  have hwmN : wm (Nn : ℝ) = ρ (Nn : ℝ) * eta P c Nn ^ 2 := by
    rw [hwmk Nn hNa0.1 hNa0.2 le_rfl, hxd Nn (hk2 Nn hNN) (by omega), hρdef]; ring
  have hr1 : ws (Nn : ℝ) ≤ wm (Nn : ℝ) := by
    rw [hwmN, hwsk Nn hN1n]; exact mul_le_mul_of_nonneg_left hle1 (hρ0 _)
  have hr2 : wm (Nn : ℝ) ≤ 2 * ws (Nn : ℝ) := by
    rw [hwmN, hwsk Nn hN1n]
    have := mul_le_mul_of_nonneg_left hle2 (hρ0 (Nn : ℝ))
    linarith only [this]
  -- the bridge parameter
  have hqc := hq c hcq'
  generalize heps : c ^ (-1 : ℝ) * Real.log c = eps at hℓ0 hwsc hqc ⊢
  have hQeps : Q * eps ≤ 1 / 32 := by
    have h := hqc
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith only [h, hℓ0]
  set r : ℝ := max (Q * eps) (1 / (Nn : ℝ) ^ 2) with hr
  have hrN : 1 / (Nn : ℝ) ^ 2 ≤ r := le_max_right _ _
  have hrQ : Q * eps ≤ r := le_max_left _ _
  have hr32 : r ≤ 1 / 32 := by
    refine max_le hQeps ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hN6]
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hrN
  set L : ℝ := (Nn : ℝ) * Real.sqrt r with hL
  have hL2 : L ^ 2 = (Nn : ℝ) ^ 2 * r := by
    rw [hL, mul_pow, Real.sq_sqrt hr0.le]
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hL1 : 1 ≤ L := by
    have h1 : 1 ≤ (Nn : ℝ) ^ 2 * r := by
      have := mul_le_mul_of_nonneg_left hrN (by positivity : (0 : ℝ) ≤ (Nn : ℝ) ^ 2)
      have e : (Nn : ℝ) ^ 2 * (1 / (Nn : ℝ) ^ 2) = 1 := by field_simp
      linarith only [this, e]
    nlinarith only [h1, hL2, hL0]
  have hL4 : 4 * L < (Nn : ℝ) := by
    have hs : Real.sqrt r < 1 / 4 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith only [hr32]
    rw [hL]; nlinarith only [hs, hN0]
  have hLW : L ^ 2 * ws (Nn : ℝ) / (Nn : ℝ) ^ 2 = r * W0 := by
    rw [hL2, ← hW0]; field_simp
  -- the integer data of the bridge
  have hint : ∀ k : ℕ, (Nn : ℝ) < 2 * k → k ≤ Nn → |wm (k : ℝ) - ws (k : ℝ)| ≤ L ^ 2 * ws (Nn : ℝ) / (Nn : ℝ) ^ 2 := by
    intro k hk hkN
    have hk' : Nn < 2 * k := by exact_mod_cast hk
    obtain ⟨hk1, hk2'⟩ := hkn0 k hk'
    rw [hLW, hwmk k hk1 hk2' (by exact_mod_cast hkN), abs_sub_comm]
    refine (hwsc k hk' (by omega)).trans ?_
    have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast (by have := hk2 k hk'; omega : 1 ≤ k)
    have hkd : |(k : ℝ) - Nn| ≤ (Nn : ℝ) / 2 := by
      have : (k : ℝ) ≤ Nn := by exact_mod_cast hkN
      rw [abs_le]; constructor <;> linarith only [hk, this]
    obtain ⟨-, hkup⟩ := hS.s1_ratio (n := (Nn : ℝ)) (by linarith only [hN6]) hkd
    have ht1k0 := hS.pos (k : ℝ) hk1r
    have hsq : t1 (k : ℝ) ^ 2 ≤ Real.exp (2 * Cm) * t1 (Nn : ℝ) ^ 2 := by
      have e : Real.exp (2 * Cm) = Real.exp Cm ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [e, ← mul_pow]
      exact pow_le_pow_left₀ ht1k0.le hkup 2
    have hteN : t1 (Nn : ℝ) ^ 2 ≤ 9 / (4 * g) * W0 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith only [hW0l]
    have h1 := mul_le_mul_of_nonneg_left (hsq.trans (mul_le_mul_of_nonneg_left hteN (Real.exp_pos _).le))
      (mul_nonneg hCwm0 hℓ0)
    have e2 : Cwm * eps * (Real.exp (2 * Cm) * (9 / (4 * g) * W0)) = Q * eps * W0 := by
      rw [hQ]; field_simp
    have h3 : Q * eps * W0 ≤ r * W0 := mul_le_mul_of_nonneg_right hrQ hW0pos.le
    linarith only [h1, e2, h3]
  obtain ⟨w, w1, w2, hwh, hweq, hwcl⟩ := hbr wm wm1 wm2 ws ws1 ws2 Cb L Nn
    (weightHyp_mono hWm hCmb) (weightHyp_mono hWs hCsb) hr1 hr2 hL1 hL4 hint
  refine ⟨t, t1, t2, t3, scaleHyp_mono hS (hCmb.trans hCf), hts1, hts2,
    ⟨w, w1, w2, hwh, fun k hn hk2a hkN => ?_, fun k hkN hk32 => ?_⟩,
    ws, ws1, ws2, weightHyp_mono hWs (hCsb.trans hCf), fun k hk hk2N => ?_, fun k hk hk2N => ?_⟩
  · rw [hweq (k : ℝ) (by exact_mod_cast hkN)]
    exact hwmk k hn hk2a (by exact_mod_cast hkN)
  · have hk2N : k ≤ 2 * Nn := by omega
    have hk' : Nn < 2 * k := by omega
    have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast (by have := hk2 k hk'; omega : 1 ≤ k)
    have hkN' : (Nn : ℝ) ≤ k := by exact_mod_cast hkN.le
    have hk32' : 2 * (k : ℝ) ≤ 3 * Nn := by exact_mod_cast hk32
    have h1 := hwcl (k : ℝ) hkN'
    rw [hLW] at h1
    have hkd : |(k : ℝ) - Nn| ≤ (Nn : ℝ) / 2 := by
      rw [abs_le]; constructor <;> linarith only [hkN', hk32']
    obtain ⟨hklo, -⟩ := hS.s1_ratio (n := (Nn : ℝ)) (by linarith only [hN6]) hkd
    have ht1k0 := hS.pos (k : ℝ) hk1r
    have ht1N0 := hS.pos (Nn : ℝ) hN1
    have hsq : t1 (Nn : ℝ) ^ 2 ≤ Real.exp (2 * Cm) * t1 (k : ℝ) ^ 2 := by
      have e : Real.exp (2 * Cm) = Real.exp Cm ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      have h0 : t1 (Nn : ℝ) ≤ Real.exp Cm * t1 (k : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hklo (Real.exp_pos Cm).le
        have hee : Real.exp Cm * Real.exp (-Cm) = 1 := by rw [← Real.exp_add]; simp
        calc t1 (Nn : ℝ) = Real.exp Cm * (Real.exp (-Cm) * t1 (Nn : ℝ)) := by
              rw [← mul_assoc, hee, one_mul]
          _ ≤ _ := h
      rw [e, ← mul_pow]
      exact pow_le_pow_left₀ ht1N0.le h0 2
    have hwsk' := hwsc k hk' hk2N
    have hrle : r ≤ Q * eps + 1 / (Nn : ℝ) ^ 2 := by
      refine max_le (by have : 0 ≤ 1 / (Nn : ℝ) ^ 2 := by positivity
                        linarith only [this]) (by have : 0 ≤ Q * eps := mul_nonneg hQ0 hℓ0
                                                  linarith only [this])
    have hrW : r * W0 ≤ (Q * eps + 1 / (Nn : ℝ) ^ 2) * (4 * Real.exp (2 * Cm) * t1 (k : ℝ) ^ 2) := by
      refine mul_le_mul hrle (hW0u.trans ?_) hW0pos.le (by positivity)
      nlinarith only [hsq]
    have hbr' : |w (k : ℝ) - epsU P c k ^ 2| ≤ |w (k : ℝ) - ws (k : ℝ)| + |ws (k : ℝ) - epsU P c k ^ 2| := by
      have := abs_add_le (w (k : ℝ) - ws (k : ℝ)) (ws (k : ℝ) - epsU P c k ^ 2)
      rwa [sub_add_sub_cancel] at this
    have hK1 : bridgeK Cb * (r * W0) ≤ bridgeK Cb * ((Q * eps + 1 / (Nn : ℝ) ^ 2) *
        (4 * Real.exp (2 * Cm) * t1 (k : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hrW hKb
    have hQ1 : Q * eps + 1 / (Nn : ℝ) ^ 2 ≤ (Q + 1) * (eps + 1 / (Nn : ℝ) ^ 2) := by
      have h0 : 0 ≤ 1 / (Nn : ℝ) ^ 2 := by positivity
      nlinarith only [hQ0, hℓ0, h0, mul_nonneg hQ0 h0]
    have hK2 : bridgeK Cb * ((Q * eps + 1 / (Nn : ℝ) ^ 2) * (4 * Real.exp (2 * Cm) * t1 (k : ℝ) ^ 2)) ≤
        4 * bridgeK Cb * Real.exp (2 * Cm) * (Q + 1) * (eps + 1 / (Nn : ℝ) ^ 2) * t1 (k : ℝ) ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hQ1 (by positivity : 0 ≤ bridgeK Cb * (4 * Real.exp (2 * Cm) * t1 (k : ℝ) ^ 2))
      nlinarith only [h]
    have hK3 : Cwm * eps * t1 (k : ℝ) ^ 2 ≤ Cwm * (eps + 1 / (Nn : ℝ) ^ 2) * t1 (k : ℝ) ^ 2 := by
      have h0 : 0 ≤ 1 / (Nn : ℝ) ^ 2 := by positivity
      have := mul_nonneg hCwm0 h0
      nlinarith only [this, sq_nonneg (t1 (k : ℝ))]
    have hfin : Cθ * (eps + 1 / (Nn : ℝ) ^ 2) * t1 (k : ℝ) ^ 2 =
        4 * bridgeK Cb * Real.exp (2 * Cm) * (Q + 1) * (eps + 1 / (Nn : ℝ) ^ 2) * t1 (k : ℝ) ^ 2 +
          Cwm * (eps + 1 / (Nn : ℝ) ^ 2) * t1 (k : ℝ) ^ 2 := by
      rw [hCθ]; ring
    rw [hfin]
    linarith only [hbr', h1, hK1, hK2, hK3, hwsk']
  · refine (hwsc k hk hk2N).trans ?_
    have : Cwm ≤ Cθ := by
      have h0 : 0 ≤ 4 * bridgeK Cb * Real.exp (2 * Cm) * (Q + 1) := by positivity
      rw [hCθ]; linarith only [h0]
    have h2 := mul_le_mul_of_nonneg_right this hℓ0
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  · have hk' : Nn < 2 * k := by omega
    have hk2' := hk2 k hk'
    have hk1n : 1 ≤ k := by omega
    have hdiff : ws (k : ℝ) - epsU P c k ^ 2 = ρ (k : ℝ) * (etaSharp P c (k : ℝ) ^ 2 - eta P c k ^ 2) := by
      rw [hwsk k hk1n, hxd k hk2' hk2N, hρdef]; ring
    have hclose : |etaSharp P c (k : ℝ) ^ 2 - eta P c k ^ 2| ≤ Chc * eps := by
      rw [abs_sub_comm, ← heps]; exact hhc c hchc k hk hk2N
    rw [hdiff, abs_mul, abs_of_nonneg (hρ0 _)]
    have h1 := mul_le_mul (hρle k hk' hk2N) hclose (abs_nonneg _) (by positivity)
    have h3 : 4 * t1 (k : ℝ) ^ 2 * (Chc * eps) = 4 * Chc * eps * t1 (k : ℝ) ^ 2 := by ring
    linarith only [h1, h3]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.bridge_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bridge_global

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
