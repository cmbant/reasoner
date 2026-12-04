module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6HeightAlg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidBand

/-!
# FIVE-U package E6, step S1h: the height comparison `η_k ≥ η_II` on `K_1 < k ≤ N_split`
(Lemma C12 (1), proof of `cts:regII-fl`)

For `N_split < 2k`, `k ≤ N_split` and `C_I ≥ 2 C_buf + 8` the pair height of `cts:design` dominates the Region-II height
evaluated at the same site: `cosh(2πη_II(χ̃_k)) - 1 ≤ cosh(2πη_k) - 1` (`coshm1_ge_II`).  The ingredients are
`Υ_k ≥ (1 - η)/(1 + ε_tip(χ̃_k))` with `η = O(c^{-4/3})` (`upsilon_lower`: `tip_exponent_eq`, `(1-u)e^u ≥ 1-u²`,
`e^{-ε} ≥ (1-ε²)/(1+ε)`), `1 - Θ ≤ c^{-3}` and `|q_sub| ≤ Q c^{-3} R` (`A ≥ 3 log c` for `K_δ ≥ K_min(ν_0)`),
`S_1 ≥ c^{-1} log c`, and the algebra `height_alg`.  This is the first half of "replacing the heights can only decrease
`B_D(x)`", which `UpperE6Real.bd_ge_comparison` turns into the comparison `B_D ≥ B_D^{II}` of the proof of C12 (1).
Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE1

lemma prod_three_ge {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hd1 : d ≤ 1) : 1 - a - b - d ≤ (1 - a) * (1 - b) * (1 - d) := by
  nlinarith only [mul_nonneg (mul_nonneg ha hb) (sub_nonneg.2 hd1), mul_nonneg ha hd, mul_nonneg hb hd]

/-- **`Υ_k ≥ (1 - η)/(1 + ε)`**: with `u = |a_1|/|a_k|`, `ε = ε_tip(x)` and `τ(x) ≤ λ (|a_k|/κ)(1 + t)`
(`τ̂ = λ|a_k|/κ`, `|τ̂ - τ| ≤ t τ̂`), `Υ ≥ (1 - (u² + u t + ε²))/(1 + ε)` for `u, ut, ε ∈ [0,1]`. -/
theorem upsilon_lower {c x : ℝ} (hc : 0 < c) (hx : xiStar < x) {k : ℕ} (hk : 2 ≤ k) {t : ℝ}
    (ht0 : 0 ≤ t) (hτ : langerTau x ≤ lam c * (|airyZero k| / kappaComb) * (1 + t))
    (hut : |airyZero 1| / |airyZero k| * t ≤ 1) (hε1 : epsTip c x ≤ 1) :
    (1 - ((|airyZero 1| / |airyZero k|) ^ 2 + (|airyZero 1| / |airyZero k|) * t + epsTip c x ^ 2)) /
        (1 + epsTip c x) ≤ Upsilon c x k := by
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  have ha1 : 0 < |airyZero 1| := abs_pos.mpr (airyZero_neg 1).ne
  have hlt := abs_airyZero_lt hk
  have hak : 0 < |airyZero k| := lt_trans ha1 hlt
  set u : ℝ := |airyZero 1| / |airyZero k| with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := by rw [hu, div_lt_one hak]; exact hlt
  have hτ0 : 0 < langerTau x := by
    have := langerTau_strictMonoOn (Set.mem_Ioi.2 xiStar_pos) (Set.mem_Ioi.2 (lt_trans xiStar_pos hx)) hx
    rwa [langerTau_xiStar] at this
  have hε0 := epsTip_nonneg hx hc
  set ε := epsTip c x with hεdef
  -- the exponent
  have hE := tip_exponent_eq hc hx
  set w : ℝ := |airyZero 1| * lam c / (kappaComb * langerTau x) with hw
  have hexp : |airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar = -ε + w := by
    rw [← hεdef] at hE; linarith only [hE]
  -- w ≥ u (1 - t)
  have hwu : u * (1 - t) ≤ w := by
    have h1 : u / (1 + t) ≤ w := by
      rw [hw, hu]
      have hs : 0 < lam c * (|airyZero k| / kappaComb) := by positivity
      have e : |airyZero 1| / |airyZero k| / (1 + t) =
          |airyZero 1| * lam c / (kappaComb * (lam c * (|airyZero k| / kappaComb) * (1 + t))) := by
        field_simp
      rw [e]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hτ hκ.le
    have h2 : u * (1 - t) ≤ u / (1 + t) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith only [hu0, ht0, mul_nonneg hu0.le (sq_nonneg t)]
    linarith only [h1, h2]
  unfold Upsilon
  rw [← hu, hexp]
  -- (1-u) e^{-ε + w} ≥ (1-u) e^{-ε} e^{u} e^{-ut}
  have h3 : Real.exp (-ε + w) ≥ Real.exp (-ε) * (Real.exp u * Real.exp (-(u * t))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hwu]
  have h4 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h5 : 1 - u * t ≤ Real.exp (-(u * t)) := by linarith [Real.add_one_le_exp (-(u * t))]
  have h6 : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
  have hu2 : (1 - u) * (1 + u) ≤ (1 - u) * Real.exp u := mul_le_mul_of_nonneg_left h4 (by linarith)
  have hq1 : 0 ≤ 1 - u * t := by linarith
  have hq2 : (1 - u ^ 2) * (1 - u * t) ≤ (1 - u) * Real.exp u * Real.exp (-(u * t)) := by
    have e : (1 - u) * (1 + u) = 1 - u ^ 2 := by ring
    rw [e] at hu2
    exact mul_le_mul hu2 h5 hq1 (mul_nonneg (by linarith) (Real.exp_pos u).le)
  have h7 : (1 - ε ^ 2) / (1 + ε) ≤ Real.exp (-ε) := by
    rw [div_le_iff₀ (by linarith)]
    have : (1 - ε) * (1 + ε) = 1 - ε ^ 2 := by ring
    nlinarith only [h6, this, hε0]
  have hmain : (1 - (u ^ 2 + u * t + ε ^ 2)) / (1 + ε) ≤ (1 - u) * (Real.exp (-ε) * (Real.exp u * Real.exp (-(u * t)))) := by
    have hp := prod_three_ge (a := u ^ 2) (b := u * t) (d := ε ^ 2) (by positivity)
      (by positivity) (by positivity) (by nlinarith only [hε0, hε1])
    have hpq : (1 - u ^ 2) * (1 - u * t) * ((1 - ε ^ 2) / (1 + ε)) ≤
        (1 - u) * Real.exp u * Real.exp (-(u * t)) * Real.exp (-ε) := by
      have h8 : 0 ≤ (1 - u ^ 2) * (1 - u * t) := mul_nonneg (by nlinarith only [hu0, hu1]) hq1
      exact mul_le_mul hq2 h7 (div_nonneg (by nlinarith only [hε0, hε1]) (by linarith))
        (mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos u).le) (Real.exp_pos _).le)
    have hdiv : (1 - (u ^ 2 + u * t + ε ^ 2)) / (1 + ε) ≤ (1 - u ^ 2) * (1 - u * t) * (1 - ε ^ 2) / (1 + ε) := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      nlinarith only [hp]
    calc (1 - (u ^ 2 + u * t + ε ^ 2)) / (1 + ε) ≤ (1 - u ^ 2) * (1 - u * t) * (1 - ε ^ 2) / (1 + ε) := hdiv
      _ = (1 - u ^ 2) * (1 - u * t) * ((1 - ε ^ 2) / (1 + ε)) := by ring
      _ ≤ _ := hpq
      _ = _ := by ring
  calc (1 - (u ^ 2 + u * t + ε ^ 2)) / (1 + ε) ≤ (1 - u) * (Real.exp (-ε) * (Real.exp u * Real.exp (-(u * t)))) := hmain
    _ ≤ (1 - u) * Real.exp (-ε + w) := mul_le_mul_of_nonneg_left h3 (by linarith)


/-- `ε_tip(x) ≤ |a_1| λ (C_1 + √2)/(2√2 κ r_0)` when `r_0 ≤ x - ξ_* ≤ 1` (`β c^{2/3} = κ/λ`, `y² ≥ π r/(C_1 + √2)`). -/
lemma epsTip_le {c x r0 : ℝ} (hc : 0 < c) (hx : xiStar < x) (hr1 : x - xiStar ≤ 1) (hr0 : 0 < r0)
    (hr : r0 ≤ x - xiStar) :
    epsTip c x ≤ |airyZero 1| * lam c * (C1c + √2) / (2 * √2 * kappaComb * r0) := by
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hpi := Real.pi_pos
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  have ha1 : 0 < |airyZero 1| := abs_pos.mpr (airyZero_neg 1).ne
  have hC1 : 0 < C1c := Real.cosh_pos _
  obtain ⟨hy0, hy1⟩ := UpperE1.yOfX_mem hx
  have hy2 : π * (x - xiStar) / (C1c + √2) ≤ yOfX x ^ 2 := UpperE1.yOfX_sq_ge hx hr1
  set y := yOfX x with hy
  have hb := betaTip_mul_rpow hc
  have hneg : (y) ^ (-2 : ℤ) = (y ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
  have hyi : (y ^ 2)⁻¹ ≤ (C1c + √2) / (π * r0) := by
    have h1 : π * r0 / (C1c + √2) ≤ y ^ 2 := by
      refine le_trans ?_ hy2
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hr hpi.le
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h1
    nlinarith only [h1]
  have hbpos : 0 < betaTip * c ^ (2 / 3 : ℝ) := by rw [hb]; positivity
  unfold epsTip
  rw [hneg]
  have h2 : (y ^ 2)⁻¹ - y ^ 2 ≤ (C1c + √2) / (π * r0) := by
    have : 0 ≤ y ^ 2 := by positivity
    linarith only [hyi, this]
  have h3 : |airyZero 1| / (betaTip * c ^ (2 / 3 : ℝ)) * (π / (2 * √2)) * ((y ^ 2)⁻¹ - y ^ 2) ≤
      |airyZero 1| / (betaTip * c ^ (2 / 3 : ℝ)) * (π / (2 * √2)) * ((C1c + √2) / (π * r0)) := by
    gcongr
  refine h3.trans (le_of_eq ?_)
  rw [hb]
  field_simp


lemma cinv_rpow {c : ℝ} (hc : 0 < c) : c ^ (-(2 / 3) : ℝ) * c ^ (2 / 3 : ℝ) = 1 := by
  rw [← Real.rpow_add hc]; norm_num

/-- **The size inputs of the height comparison**: for `N_split < 2k`, `k ≤ N_split`, `x = χ̃_k`, `s = |a_k|/κ`:
`k ≥ ν_0 c/3`, `u = |a_1|/|a_k| ≤ U_0 c^{-2/3}`, `λ s (1 - T_0 c^{-1}) ≤ τ(x) ≤ λ s (1 + T_0 c^{-1})` and `ε_tip(x) ≤ E_1 c^{-2/3}`. -/
theorem site_inputsOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) (hν2 : (P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ 1 / 8) :
    ∃ U0 T0 E1 c1 : ℝ, 0 < U0 ∧ 0 < T0 ∧ 0 < E1 ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ,
      Nsplit P c < 2 * k → k ≤ Nsplit P c →
      2 ≤ k ∧ P.ν0 / 3 * c ≤ k ∧ xiStar < chiTildeOf D P c k ∧ chiTildeOf D P c k - xiStar ≤ 1 / 2 ∧
      |airyZero 1| / |airyZero k| ≤ U0 * c ^ (-(2 / 3) : ℝ) ∧
      langerTau (chiTildeOf D P c k) ≤ lam c * (|airyZero k| / kappaComb) * (1 + T0 * c⁻¹) ∧
      epsTip c (chiTildeOf D P c k) ≤ E1 * c ^ (-(2 / 3) : ℝ) ∧
      lam c * (|airyZero k| / kappaComb) * (1 - T0 * c⁻¹) ≤ langerTau (chiTildeOf D P c k) := by
  obtain ⟨cs, Cs', hcs, hCs', hsite⟩ := airySite_two_sided
  obtain ⟨CΨ, hCΨ, hΨ⟩ := psiOf_bound D.toOuterStripDatum
  obtain ⟨c1m, hc1m, hm⟩ := mid_pointOf D P hν
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hkt := kTip_pos
  have hν0 := P.ν0_pos
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hC1 : 0 < C1c := Real.cosh_pos _
  have hK0 := c1K0_pos
  have ha1 : 0 < |airyZero 1| := abs_pos.mpr (airyZero_neg 1).ne
  obtain ⟨t0, ht0⟩ : ∃ t0 : ℝ, t0 = P.ν0 / 3 := ⟨_, rfl⟩
  have ht00 : 0 < t0 := by rw [ht0]; positivity
  set s0 : ℝ := cs * t0 ^ (2 / 3 : ℝ) with hs0
  have hs00 : 0 < s0 := by positivity
  set L0 : ℝ := kTip ^ (-(2 / 3) : ℝ) * s0 with hL0
  have hL00 : 0 < L0 := by positivity
  refine ⟨|airyZero 1| / (kappaComb * s0), CΨ / L0, |airyZero 1| * (C1c + √2) * (1 + c1K0) / (√2 * kappaComb * s0),
    max (max c1m ((16 * P.Kδ) ^ 2 + 1)) (6 / P.ν0), by positivity, by positivity, by positivity, ?_, ?_⟩
  · exact le_trans hc1m ((le_max_left _ _).trans (le_max_left _ _))
  intro c hc k h2k hkN
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcm, hcK⟩, hc6⟩ := hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ), P.Kδ_pos]
  have hc0 : 0 < c := by linarith
  -- k is large
  have h3 : 6 ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hc6; linarith
  have hkc : t0 * c ≤ k := by
    have h1 : P.ν0 * c < (Nsplit P c : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : ((Nsplit P c : ℕ) : ℝ) + 1 ≤ 2 * (k : ℝ) := by exact_mod_cast h2k
    rw [ht0]; nlinarith only [h1, h2, h3]
  have hk2 : 2 ≤ k := by
    have h4 : (2 : ℝ) ≤ t0 * c := by rw [ht0]; nlinarith only [h3]
    have : (2 : ℝ) ≤ k := h4.trans hkc
    exact_mod_cast this
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨hxi, htau, hx2, hx3, hlams, -⟩ := hm c hcm k hk2 hkN
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  set x := chiTildeOf D P c k with hxdef
  -- s_k
  have hnode : airySite k = |airyZero k| / kappaComb := airySite_nodes (by omega)
  have hsk : s0 * c ^ (2 / 3 : ℝ) ≤ airySite k := by
    have h1 := (hsite k hk2).1
    have h2 : (t0 * c) ^ (2 / 3 : ℝ) ≤ (k : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hkc (by norm_num)
    rw [Real.mul_rpow ht00.le hc0.le] at h2
    calc s0 * c ^ (2 / 3 : ℝ) = cs * (t0 ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ)) := by rw [hs0]; ring
      _ ≤ cs * (k : ℝ) ^ (2 / 3 : ℝ) := by gcongr
      _ ≤ _ := h1
  have hcp : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hcn : 0 < c ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hcc := cinv_rpow hc0
  have hs_pos : 0 < airySite k := by have := mul_pos hs00 hcp; linarith
  have hak : |airyZero k| = kappaComb * airySite k := by rw [hnode]; field_simp
  have hdiff := UpperE1.tauHatOf_sub_tau_le D P hc0 hΨ (delta_pos P hc1').le (by
    have := delta_lt_quarter P (by linarith : (16 * P.Kδ) ^ 2 + 1 ≤ c); linarith) hxi
  have hlamL : L0 ≤ lam c * airySite k := by
    have h2 := mul_le_mul_of_nonneg_left hsk hlam0.le
    have e : lam c * (s0 * c ^ (2 / 3 : ℝ)) = L0 := by
      rw [lam_eq hc0, hL0]
      calc kTip ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ) * (s0 * c ^ (2 / 3 : ℝ)) =
          kTip ^ (-(2 / 3) : ℝ) * s0 * (c ^ (-(2 / 3) : ℝ) * c ^ (2 / 3 : ℝ)) := by ring
        _ = _ := by rw [hcc, mul_one]
    linarith only [h2, e]
  have h3 : CΨ / c ≤ lam c * airySite k * (CΨ / L0 * c⁻¹) := by
    have : CΨ / c = CΨ * c⁻¹ := by ring
    rw [this]
    have : CΨ / L0 * L0 ≤ CΨ / L0 * (lam c * airySite k) := mul_le_mul_of_nonneg_left hlamL (by positivity)
    have e3 : CΨ / L0 * L0 = CΨ := by field_simp
    have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc0.le
    nlinarith only [this, e3, hci, mul_le_mul_of_nonneg_right this hci]
  refine ⟨hk2, by rw [← ht0]; exact hkc, hxi, ?_, ?_, ?_, ?_, ?_⟩
  · -- x - ξ* ≤ 1/2
    have : lam c * airySite k ≤ 2 * (P.ν0 / kTip) ^ (2 / 3 : ℝ) := hlams
    linarith only [hx2, this, hν2]
  · -- u ≤ U0 c^{-2/3}
    rw [hak]
    have e : |airyZero 1| / (kappaComb * airySite k) ≤ |airyZero 1| / (kappaComb * (s0 * c ^ (2 / 3 : ℝ))) :=
      div_le_div_of_nonneg_left ha1.le (by positivity) (mul_le_mul_of_nonneg_left hsk hκ.le)
    refine e.trans (le_of_eq ?_)
    rw [Real.rpow_neg hc0.le]; field_simp
  · -- τ ≤ λ s (1 + T0/c)
    have h1 : langerTau x ≤ lam c * airySite k + CΨ / c := by
      have := (abs_le.mp hdiff).1
      linarith only [this, htau]
    rw [hak]
    have e2 : kappaComb * airySite k / kappaComb = airySite k := by field_simp
    rw [e2]
    nlinarith only [h1, h3]
  · -- ε_tip
    have hr0 : 0 < lam c * airySite k / (2 * (1 + c1K0)) := by positivity
    have := epsTip_le (c := c) hc0 hxi (by linarith only [hx2, hlams, hν2]) hr0 hx3
    refine this.trans ?_
    have hlam1 : lam c * airySite k ≠ 0 := by positivity
    have e : |airyZero 1| * lam c * (C1c + √2) / (2 * √2 * kappaComb * (lam c * airySite k / (2 * (1 + c1K0)))) =
        |airyZero 1| * (C1c + √2) * (1 + c1K0) / (√2 * kappaComb * airySite k) := by
      field_simp
    rw [e]
    have : |airyZero 1| * (C1c + √2) * (1 + c1K0) / (√2 * kappaComb * airySite k) ≤
        |airyZero 1| * (C1c + √2) * (1 + c1K0) / (√2 * kappaComb * (s0 * c ^ (2 / 3 : ℝ))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hsk (by positivity))
    refine this.trans (le_of_eq ?_)
    rw [Real.rpow_neg hc0.le]; field_simp
  · -- τ ≥ λ s (1 - T0/c)
    have h1 : lam c * airySite k - CΨ / c ≤ langerTau x := by
      have := (abs_le.mp hdiff).2
      linarith only [this, htau]
    rw [hak]
    have e2 : kappaComb * airySite k / kappaComb = airySite k := by field_simp
    rw [e2]
    nlinarith only [h1, h3]

lemma log_zc_le {c : ℝ} (hc0 : 0 < c) :
    Real.log c * (c ^ (-(1 / 3) : ℝ)) ^ 2 ≤ 3 * c ^ (-(1 / 3) : ℝ) := by
  have hzc0 : 0 < c ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hlog3 : Real.log c ≤ 3 * c ^ (1 / 3 : ℝ) := by
    have := Real.log_le_rpow_div hc0.le (by norm_num : (0 : ℝ) < 1 / 3)
    have e : c ^ (1 / 3 : ℝ) / (1 / 3) = 3 * c ^ (1 / 3 : ℝ) := by ring
    linarith only [this, e]
  have hc13 : c ^ (1 / 3 : ℝ) * c ^ (-(1 / 3) : ℝ) = 1 := by
    rw [← Real.rpow_add hc0]; norm_num
  have h1 := mul_le_mul_of_nonneg_right hlog3 (sq_nonneg (c ^ (-(1 / 3) : ℝ)))
  have : 3 * c ^ (1 / 3 : ℝ) * (c ^ (-(1 / 3) : ℝ)) ^ 2 =
      3 * c ^ (-(1 / 3) : ℝ) * (c ^ (1 / 3 : ℝ) * c ^ (-(1 / 3) : ℝ)) := by ring
  rw [hc13] at this; linarith only [h1, this]


/-- **The size inputs of the height comparison** (Virasoro specialisation). -/
theorem site_inputs (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) (hν2 : (P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ 1 / 8) :
    ∃ U0 T0 E1 c1 : ℝ, 0 < U0 ∧ 0 < T0 ∧ 0 < E1 ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ,
      Nsplit P c < 2 * k → k ≤ Nsplit P c →
      2 ≤ k ∧ P.ν0 / 3 * c ≤ k ∧ xiStar < chiTilde P c k ∧ chiTilde P c k - xiStar ≤ 1 / 2 ∧
      |airyZero 1| / |airyZero k| ≤ U0 * c ^ (-(2 / 3) : ℝ) ∧
      langerTau (chiTilde P c k) ≤ lam c * (|airyZero k| / kappaComb) * (1 + T0 * c⁻¹) ∧
      epsTip c (chiTilde P c k) ≤ E1 * c ^ (-(2 / 3) : ℝ) ∧
      lam c * (|airyZero k| / kappaComb) * (1 - T0 * c⁻¹) ≤ langerTau (chiTilde P c k) := by
  obtain ⟨U0, T0, E1, c1, hU0, hT0, hE1, hc1, h⟩ := site_inputsOf virasoroOuterTipDatum P hν hν2
  refine ⟨U0, T0, E1, c1, hU0, hT0, hE1, hc1, fun c hc k h2k hkN => ?_⟩
  have hc0 : 0 < c := by linarith
  have hsh : xiStar ≤ chiSh P c (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ k := by
      have := (h c hc k h2k hkN).1; exact_mod_cast (by omega : 1 ≤ k)
    exact (chiSh_spec_half P hc0 (by linarith)).1.le
  have heq := chiTildeOf_virasoro P c (k : ℝ) hsh
  simpa only [heq] using h c hc k h2k hkN

/-- **The height comparison `η_k ≥ η_II(χ̃_k)` on `K_1 < k ≤ N_split`** (`S1h`).  There are `ν_*` and `K_min(ν_0)` such that
for `ν_0 ≤ ν_*`, `K_δ ≥ K_min(ν_0)`, `C_I ≥ 2 C_buf + 8` and `c` large (depending on `P`):
`cosh(2πη_II(χ̃_k)) - 1 ≤ cosh(2πη_k) - 1` for `N_split < 2k`, `k ≤ N_split`. -/
theorem coshm1Of_ge_II (D : UpperDatum) :
    ∃ νs : ℝ, 0 < νs ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs → Km P.ν0 ≤ P.Kδ →
      2 * P.Cbuf + 8 ≤ P.CI → ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ,
        Nsplit P.toCutoffParams c < 2 * k → k ≤ Nsplit P.toCutoffParams c →
        coshm1II P c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c k) ≤ coshm1Of D P c k := by
  obtain ⟨Q, B3, B4, rW, hQ, hB3, hB4, hrW, hrW1, Cσ, hCσ, hfacts⟩ := mid_factsOf D
  have hkt := kTip_pos
  refine ⟨min (kTip / 10) (kTip * (rW / 8) ^ (3 / 2 : ℝ)), lt_min (by positivity) (by positivity),
    fun ν => 3 / (B3 * ((ν / 3) ^ (1 / 3 : ℝ)) ^ 2), fun P hνP hKP hCIP => ?_⟩
  have hν : P.ν0 ≤ kTip / 10 := hνP.trans (min_le_left _ _)
  have hu : (P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ rW / 8 := by
    have h1 : P.ν0 / kTip ≤ (rW / 8) ^ (3 / 2 : ℝ) := by
      rw [div_le_iff₀ hkt]; have := hνP.trans (min_le_right _ _); linarith
    calc (P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ ((rW / 8) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (by have := P.ν0_pos; positivity) h1 (by norm_num)
      _ = rW / 8 := by rw [← Real.rpow_mul (by positivity)]; norm_num
  have hν2 : (P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ 1 / 8 := by linarith only [hu, hrW1]
  have hsm : 4 * (P.ν0 / kTip) ^ (2 / 3 : ℝ) < rW := by linarith only [hu, hrW]
  obtain ⟨U0, T0, E1, c1s, hU0, hT0, hE1, hc1s, hsite⟩ := site_inputsOf D.toOuterTipDatum P.toCutoffParams hν hν2
  obtain ⟨c1a, hc1a, hf⟩ := hfacts P.toCutoffParams hν hsm
  have hν0 := P.ν0_pos
  have hK := P.Kδ_pos
  have hCb := P.one_le_Cbuf
  have hCI0 : 0 < P.CI := by linarith
  set Cη : ℝ := U0 ^ 2 + U0 * T0 + E1 ^ 2 with hCη
  have hCη0 : 0 < Cη := by positivity
  set ε0 : ℝ := min (1 / 2) (min (1 / (8 * Cη + 1)) (min (1 / (8 * Q + 1)) (min (1 / (3 * P.CI))
    (min (1 / (2 * E1 + 1)) (1 / (T0 + 1)))))) with hε0
  have hε00 : 0 < ε0 := lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  obtain ⟨c1z, hc1z, hz⟩ := exists_rpow_neg_le (p := 1 / 3) (ε := ε0) (by norm_num) hε00
  refine ⟨max (max (max c1s c1a) (max c1z ((8 * P.Kδ) ^ 2 + 1))) (max (Real.exp 1 + 1) (3 * ((P.n0 : ℝ) + 1) / P.ν0)),
    ?_, fun c hc k h2k hkN => ?_⟩
  · exact le_trans hc1s ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcs, hca⟩, hcz, hc8⟩, hcE, hcn⟩ := hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (8 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  obtain ⟨hk2, hkc, hxi, hxr, hu1, hτ, hε, -⟩ := hsite c hcs k h2k hkN
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hk0 : (0 : ℝ) < k := by linarith
  have hn0 : ¬ k ≤ P.n0 := by
    intro h
    have h3 : 3 * ((P.n0 : ℝ) + 1) ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hcn; linarith
    have : (k : ℝ) ≤ P.n0 := by exact_mod_cast h
    nlinarith only [hkc, h3, this]
  have hlog1 : 1 ≤ Real.log c := by
    rw [Real.le_log_iff_exp_le hc0]; linarith
  -- the small parameter
  set zc : ℝ := c ^ (-(1 / 3) : ℝ) with hzc
  have hzc0 : 0 < zc := Real.rpow_pos_of_pos hc0 _
  have hzcε : zc ≤ ε0 := hz c hcz
  have hzc12 : zc ≤ 1 / 2 := hzcε.trans (min_le_left _ _)
  have hzc1 : zc ≤ 1 := by linarith
  have hzcCη : zc ≤ 1 / (8 * Cη + 1) := hzcε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hzcQ : zc ≤ 1 / (8 * Q + 1) :=
    hzcε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hzcCI : zc ≤ 1 / (3 * P.CI) :=
    hzcε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hzcE : zc ≤ 1 / (2 * E1 + 1) :=
    hzcε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))
  have hzcT : zc ≤ 1 / (T0 + 1) :=
    hzcε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))))
  have e1 : c ^ (-1 : ℝ) = zc ^ 3 := rpow_eq_pow hc0.le _ 3 _ (by norm_num)
  have e2 : c ^ (-(2 / 3) : ℝ) = zc ^ 2 := rpow_eq_pow hc0.le _ 2 _ (by norm_num)
  have e3 : c ^ (-3 : ℝ) = zc ^ 9 := rpow_eq_pow hc0.le _ 9 _ (by norm_num)
  have e4 : c⁻¹ = zc ^ 3 := by rw [← e1, Real.rpow_neg_one]
  set ℓ : ℝ := c ^ (-1 : ℝ) * Real.log c with hℓ
  have hℓ3 : zc ^ 3 ≤ ℓ := by
    rw [hℓ, e1]; nlinarith only [hlog1, pow_pos hzc0 3]
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (pow_pos hzc0 3) hℓ3
  have hℓ2 : ℓ ≤ 3 * zc ^ 2 := by
    have := log_zc_le hc0
    rw [← hzc] at this
    rw [hℓ, e1]
    nlinarith only [this, hzc0]
  have hCIℓ : P.CI * ℓ ≤ 1 := by
    have h1 : zc * (3 * P.CI) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hzcCI; linarith only [hzcCI]
    have h2 : zc ^ 2 ≤ zc := by nlinarith only [hzc0, hzc1]
    nlinarith only [hℓ2, h1, h2, hCI0, hzc0, mul_le_mul_of_nonneg_left hℓ2 hCI0.le,
      mul_le_mul_of_nonneg_left h2 hCI0.le]
  obtain ⟨⟨hxi', hxW⟩, ⟨hτr0, hτru⟩, hq, hAlo, hAhi⟩ := hf c hca k hk2 hkN
  have hδ0 := delta_pos P.toCutoffParams hc1'
  have hδ4 := delta_le_quarter P.toCutoffParams hc8
  obtain ⟨hR0, -, -⟩ := Rdel_facts hxi hδ0 hδ4
  set x := chiTildeOf D.toOuterTipDatum P.toCutoffParams c k with hxdef
  set R := Rdel (delta P.toCutoffParams c) x with hRdef
  set A : ℝ := 2 ^ (2 / 3 : ℝ) * tauReg P.toCutoffParams c (aOfX x) * |airyZero k| with hA
  -- g = c^{-1/3} k^{1/3}
  set zk : ℝ := (k : ℝ) ^ (1 / 3 : ℝ) with hzk
  have hzk0 : 0 < zk := Real.rpow_pos_of_pos hk0 _
  set g : ℝ := zc * zk with hg
  have hg0 : 0 < g := mul_pos hzc0 hzk0
  have hg3 : g ^ 3 = zc ^ 3 * (k : ℝ) := by
    have : zk ^ 3 = k := by
      rw [← rpow_eq_pow hk0.le (1 / 3 : ℝ) 3 1 (by norm_num), Real.rpow_one]
    rw [hg, mul_pow, this]
  have hg1 : g ≤ 1 := by
    have h1 : (k : ℝ) ≤ c := by
      have := (Nat.cast_le (α := ℝ)).mpr hkN
      have h2 : (Nsplit P.toCutoffParams c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
      have h3 : P.ν0 * c ≤ c := by have := P.ν0_lt_one; nlinarith only [this, hc0]
      linarith only [this, h2, h3]
    have h4 : zc ^ 3 * c = 1 := by rw [← e4, inv_mul_cancel₀ hc0.ne']
    have h5 : g ^ 3 ≤ 1 := by rw [hg3]; nlinarith only [h1, h4, pow_pos hzc0 3]
    by_contra h6; push Not at h6
    have : 1 < g ^ 3 := one_lt_pow₀ h6 (by norm_num)
    linarith
  set g0 : ℝ := (P.ν0 / 3) ^ (1 / 3 : ℝ) with hg0def
  have hg00 : 0 < g0 := Real.rpow_pos_of_pos (by positivity) _
  have hg03 : g0 ^ 3 = P.ν0 / 3 := by
    rw [hg0def, ← rpow_eq_pow (by positivity) (1 / 3 : ℝ) 3 1 (by norm_num), Real.rpow_one]
  have hgg0 : g0 ≤ g := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) hg0.le ?_
    rw [hg03, hg3]
    have h4 : zc ^ 3 * c = 1 := by rw [← e4, inv_mul_cancel₀ hc0.ne']
    have h5 := mul_le_mul_of_nonneg_left hkc (pow_pos hzc0 3).le
    have h6 : zc ^ 3 * (P.ν0 / 3 * c) = P.ν0 / 3 * (zc ^ 3 * c) := by ring
    rw [h6, h4, mul_one] at h5
    exact h5
  -- A ≥ 3 log c
  have hAlo' : 3 * Real.log c ≤ A := by
    have h1 : B3 * (P.Kδ * Real.log c) * g ^ 2 ≤ A := hAlo
    have h2 : 3 ≤ B3 * P.Kδ * g0 ^ 2 := by
      have h5 : 3 / (B3 * g0 ^ 2) ≤ P.Kδ := hKP
      rw [div_le_iff₀ (by positivity)] at h5; linarith only [h5]
    have h3 : g0 ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ hg00.le hgg0 2
    have h4 : 3 ≤ B3 * P.Kδ * g ^ 2 := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    have hl0 : 0 ≤ Real.log c := Real.log_nonneg hc1'.le
    nlinarith only [h1, h4, hl0]
  have hex : Real.exp (-A) ≤ zc ^ 9 := by
    calc Real.exp (-A) ≤ Real.exp (Real.log c * (-3)) := Real.exp_le_exp.mpr (by linarith only [hAlo'])
      _ = c ^ (-3 : ℝ) := by rw [Real.rpow_def_of_pos hc0]
      _ = zc ^ 9 := e3
  have hex0 : 0 < Real.exp (-A) := Real.exp_pos _
  set Θ : ℝ := 1 - Real.exp (-A) with hΘ
  have hz6 : zc ^ 6 ≤ 1 / 64 := by
    have : zc ^ 6 ≤ (1 / 2) ^ 6 := pow_le_pow_left₀ hzc0.le hzc12 6
    linarith only [this]
  have hθ : zc ^ 9 ≤ ℓ / 8 := by
    have : zc ^ 9 = zc ^ 3 * zc ^ 6 := by ring
    rw [this]; nlinarith only [hz6, hℓ3, pow_pos hzc0 3]
  have hθ' : Q * zc ^ 9 ≤ ℓ / 8 := by
    have h1 : Q * zc ≤ 1 / 8 := by
      have : zc * (8 * Q + 1) ≤ 1 := by rw [le_div_iff₀ (by positivity)] at hzcQ; linarith only [hzcQ]
      nlinarith only [this, hzc0, hQ]
    have h2 : zc ^ 6 ≤ zc := by
      have : zc ^ 6 = zc * zc ^ 5 := by ring
      have h5 : zc ^ 5 ≤ 1 := pow_le_one₀ hzc0.le hzc1
      rw [this]; nlinarith only [h5, hzc0]
    have : Q * zc ^ 9 = zc ^ 3 * (Q * zc ^ 6) := by ring
    rw [this]
    have h3 : Q * zc ^ 6 ≤ Q * zc := mul_le_mul_of_nonneg_left h2 hQ.le
    nlinarith only [h1, h3, hℓ3, pow_pos hzc0 3]
  have hq' : |qSubOf D P.toCutoffParams c x| ≤ Q * zc ^ 9 * R := by
    refine hq.trans ?_
    have h1 : g ^ 2 ≤ 1 := by nlinarith only [hg1, hg0]
    have h2 : Q * g ^ 2 * Real.exp (-A) ≤ Q * 1 * zc ^ 9 := by
      have := mul_le_mul (mul_le_mul_of_nonneg_left h1 hQ.le) hex hex0.le (by positivity)
      linarith only [this]
    have := mul_le_mul_of_nonneg_right h2 hR0.le
    simpa using this
  -- the factor Υ
  have ha1 : 0 < |airyZero 1| := abs_pos.mpr (airyZero_neg 1).ne
  have hlt := UpperE1.abs_airyZero_lt hk2
  have hak : 0 < |airyZero k| := lt_trans ha1 hlt
  set u : ℝ := |airyZero 1| / |airyZero k| with hudef
  have hu0 : 0 < u := by positivity
  have hu1' : u < 1 := by rw [hudef, div_lt_one hak]; exact hlt
  set ε : ℝ := epsTip c x with hεdef
  have hε0' : 0 ≤ ε := epsTip_nonneg hxi hc0
  have huU : u ≤ U0 * zc ^ 2 := by rw [← e2]; exact hu1
  have hεE : ε ≤ E1 * zc ^ 2 := by rw [← e2]; exact hε
  have hzc2 : zc ^ 2 ≤ zc := by nlinarith only [hzc0, hzc1]
  have hεhalf : ε ≤ 1 / 2 := by
    have h1 : E1 * zc ≤ 1 / 2 := by
      have : zc * (2 * E1 + 1) ≤ 1 := by rw [le_div_iff₀ (by positivity)] at hzcE; linarith only [hzcE]
      nlinarith only [this, hzc0, hE1]
    nlinarith only [hεE, mul_le_mul_of_nonneg_left hzc2 hE1.le, h1]
  have ht0 : 0 ≤ T0 * zc ^ 3 := by positivity
  have hzc3 : zc ^ 3 ≤ zc := by
    have : zc ^ 3 = zc * zc ^ 2 := by ring
    have h5 : zc ^ 2 ≤ 1 := pow_le_one₀ hzc0.le hzc1
    rw [this]; nlinarith only [h5, hzc0]
  have ht1 : T0 * zc ^ 3 ≤ 1 := by
    have h1 : T0 * zc ≤ 1 := by
      have : zc * (T0 + 1) ≤ 1 := by rw [le_div_iff₀ (by positivity)] at hzcT; linarith only [hzcT]
      nlinarith only [this, hzc0, hT0]
    nlinarith only [mul_le_mul_of_nonneg_left hzc3 hT0.le, h1]
  have hut : u * (T0 * zc ^ 3) ≤ 1 := by nlinarith only [hu1', ht1, ht0, hu0]
  have hτ' : langerTau x ≤ lam c * (|airyZero k| / kappaComb) * (1 + T0 * zc ^ 3) := by
    rw [← e4]; exact hτ
  have hΥ := upsilon_lower hc0 hxi hk2 ht0 hτ' hut (by linarith only [hεhalf])
  set η : ℝ := u ^ 2 + u * (T0 * zc ^ 3) + ε ^ 2 with hη
  have hη0 : 0 ≤ η := by positivity
  have hηℓ : η ≤ ℓ / 8 := by
    have h1 : u ^ 2 ≤ U0 ^ 2 * zc ^ 4 := by
      calc u ^ 2 ≤ (U0 * zc ^ 2) ^ 2 := pow_le_pow_left₀ hu0.le huU 2
        _ = U0 ^ 2 * zc ^ 4 := by ring
    have h2 : ε ^ 2 ≤ E1 ^ 2 * zc ^ 4 := by
      calc ε ^ 2 ≤ (E1 * zc ^ 2) ^ 2 := pow_le_pow_left₀ hε0' hεE 2
        _ = E1 ^ 2 * zc ^ 4 := by ring
    have h4 : zc ^ 4 ≤ zc ^ 3 := by
      have : zc ^ 4 = zc * zc ^ 3 := by ring
      have h5 : zc ^ 3 ≤ 1 := pow_le_one₀ hzc0.le hzc1
      rw [this]; nlinarith only [h5, pow_pos hzc0 3, hzc1]
    have h3 : u * (T0 * zc ^ 3) ≤ U0 * T0 * zc ^ 4 := by
      have : u * (T0 * zc ^ 3) ≤ U0 * zc ^ 2 * (T0 * zc ^ 3) := mul_le_mul_of_nonneg_right huU ht0
      have e : U0 * zc ^ 2 * (T0 * zc ^ 3) = U0 * T0 * zc ^ 5 := by ring
      have h5 : zc ^ 5 ≤ zc ^ 4 := by
        have : zc ^ 5 = zc * zc ^ 4 := by ring
        have h6 : zc ^ 4 ≤ 1 := pow_le_one₀ hzc0.le hzc1
        rw [this]; nlinarith only [h6, pow_pos hzc0 4, hzc1]
      nlinarith only [this, e, h5, mul_pos hU0 hT0]
    have hsum : η ≤ Cη * zc ^ 4 := by rw [hη, hCη]; nlinarith only [h1, h2, h3]
    have hC : Cη * zc ≤ 1 / 8 := by
      have : zc * (8 * Cη + 1) ≤ 1 := by rw [le_div_iff₀ (by positivity)] at hzcCη; linarith only [hzcCη]
      nlinarith only [this, hzc0, hCη0]
    have h6 : Cη * zc ^ 4 = zc ^ 3 * (Cη * zc) := by ring
    nlinarith only [hsum, h6, hC, hℓ3, pow_pos hzc0 3]
  -- S1, S2
  have hS1 : ℓ ≤ (k : ℝ) ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) +
      lam c * (k : ℝ) ^ (-(1 / 3) : ℝ) + c ^ (-1 : ℝ) * Real.log c := by
    have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
    have h2 : 0 ≤ (k : ℝ) ^ (-2 : ℝ) := (Real.rpow_pos_of_pos hk0 _).le
    have h3 : 0 ≤ (k : ℝ) ^ (-(2 / 3) : ℝ) := (Real.rpow_pos_of_pos hk0 _).le
    have h4 : 0 ≤ (k : ℝ) ^ (-(1 / 3) : ℝ) := (Real.rpow_pos_of_pos hk0 _).le
    have : 0 ≤ c ^ (-(1 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) := mul_nonneg hzc0.le h3
    have : 0 ≤ lam c * (k : ℝ) ^ (-(1 / 3) : ℝ) := mul_nonneg hlam0.le h4
    rw [hℓ]; linarith only [h2, ‹0 ≤ c ^ (-(1 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ)›, this]
  have hτreg0 : 0 ≤ tauReg P.toCutoffParams c (aOfX x) := hτr0.le
  have hS2 := (S2_le (c := c) (k := (k : ℝ)) (τ := tauReg P.toCutoffParams c (aOfX x)) hc0 hk1
    (by have := (Nat.cast_le (α := ℝ)).mpr hkN
        have h2 : (Nsplit P.toCutoffParams c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
        have h3 : P.ν0 * c ≤ c := by have := P.ν0_lt_one; nlinarith only [this, hc0]
        linarith only [this, h2, h3]) hτreg0 (by linarith only [hzc1])).1
  -- assemble
  have hcosh := coshm1Of_mid_eq D P c k hn0 hkN
  rw [← hxdef] at hcosh
  rw [← hRdef, ← hA, ← hΘ] at hcosh
  unfold coshm1II
  rw [← hRdef, ← hεdef]
  rw [hcosh]
  have hfin := height_alg (R := R) (Υ := Upsilon c x k) (ε := ε) (η := η) (Θ := Θ)
    (q := qSubOf D P.toCutoffParams c x) (CI := P.CI) (Cb := P.Cbuf) (ℓ := ℓ) (θ := zc ^ 9) (θ' := Q * zc ^ 9)
    hR0 hℓ0 hCb hCIP hCIℓ hε0' hεhalf hΥ hη0 hηℓ (by rw [hΘ]; linarith only [hex]) (by positivity) hθ hq'
    (by positivity) hθ' hS1 hS2.le
  have e5 : P.Cbuf * R * c ^ (-1 : ℝ) * Real.log c = P.Cbuf * R * ℓ := by rw [hℓ]; ring
  rw [e5]
  exact hfin

/-- **The height comparison `η_k ≥ η_II(χ̃_k)` on `K_1 < k ≤ N_split`** (Virasoro specialisation). -/
theorem coshm1_ge_II :
    ∃ νs : ℝ, 0 < νs ∧ ∃ Km : ℝ → ℝ, ∀ P : UpperParams, P.ν0 ≤ νs → Km P.ν0 ≤ P.Kδ →
      2 * P.Cbuf + 8 ≤ P.CI → ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ,
        Nsplit P.toCutoffParams c < 2 * k → k ≤ Nsplit P.toCutoffParams c →
        coshm1II P c (chiTilde P.toCutoffParams c k) ≤ coshm1 P c k := by
  obtain ⟨νs, hνs, Km, h⟩ := coshm1Of_ge_II virasoroUpperDatum
  refine ⟨min νs (kTip / 10), lt_min hνs (by have := kTip_pos; positivity), Km, fun P hν hK hCI => ?_⟩
  obtain ⟨c1, hc1, hc⟩ := h P (hν.trans (min_le_left _ _)) hK hCI
  obtain ⟨c1m, hc1m, hm⟩ := mid_point P.toCutoffParams (hν.trans (min_le_right _ _))
  refine ⟨max (max c1 c1m) (6 / P.ν0), le_trans hc1 ((le_max_left _ _).trans (le_max_left _ _)), fun c hcc k h2k hkN => ?_⟩
  have hc1' : c1 ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hcc
  have hcm : c1m ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hcc
  have hc6 : 6 / P.ν0 ≤ c := (le_max_right _ _).trans hcc
  have hc0 : 0 < c := by linarith
  have hk2 : 2 ≤ k := by
    have hν0 := P.ν0_pos
    have h3 : 6 ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hc6; linarith
    have h1 : P.ν0 * c < (Nsplit P.toCutoffParams c : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : ((Nsplit P.toCutoffParams c : ℕ) : ℝ) + 1 ≤ 2 * (k : ℝ) := by exact_mod_cast h2k
    have : (2 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hsh : xiStar ≤ chiSh P.toCutoffParams c (k : ℝ) :=
    (chiSh_spec_half P.toCutoffParams hc0 (by linarith)).1.le
  have hct : xiStar ≤ chiTilde P.toCutoffParams c (k : ℝ) := (hm c hcm k hk2 hkN).1.le
  have h1 := hc c hc1' k h2k hkN
  rw [virasoroUpperDatum_toOuterTipDatum, chiTildeOf_virasoro P.toCutoffParams c (k : ℝ) hsh,
    coshm1Of_virasoro_mid P c hsh hct] at h1
  exact h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.upsilon_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upsilon_lower

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.epsTip_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms epsTip_le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.site_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms site_inputs

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.coshm1_ge_II' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coshm1_ge_II

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
