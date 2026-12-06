module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1TaperBound
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Height
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Sum
public import FormalResearch.Special.AiryCftMittagLeffler

/-!
# FIVE-U package E1, the sites `χ̃_k` in the middle band (Lemma C11 (1), `cts:design`)

For `2 ≤ k ≤ N_split`, `θ(k/N) = 1`, so `χ̃_k = τ̂^{-1}(λ s_Ai(k))` with `s_Ai(k) = |a_k|/κ_comb`.  This file proves the
geometry of the site at `x = χ̃_k`: `ξ_* < x`, `τ̂(x) = λ s_Ai(k)` (so `κ_comb σ̂(x) = |a_k|`), and
`λ s_Ai(k)/(2(1+C_1)) ≤ x - ξ_* ≤ 2 λ s_Ai(k) ≤ 4 (ν_0/k_tip)^{2/3}`, and `τ(x) ≥ (2/3) λ s_Ai(k)`; and `c_s k^{2/3} ≤ s_Ai(k) ≤ C_s k^{2/3}`.
Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

/-- `|a_k|/κ_comb` against `k^{2/3}`: `c_s k^{2/3} ≤ s_Ai(k) ≤ C_s k^{2/3}` for `k ≥ 2`. -/
lemma airySite_two_sided : ∃ cs Cs : ℝ, 0 < cs ∧ 0 < Cs ∧ ∀ k : ℕ, 2 ≤ k →
    cs * (k : ℝ) ^ (2 / 3 : ℝ) ≤ airySite k ∧ airySite k ≤ Cs * (k : ℝ) ^ (2 / 3 : ℝ) := by
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  refine ⟨5 / 2 / kappaComb, 50001, by positivity, by norm_num, fun k hk2 => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hk0 : (0 : ℝ) < k := by linarith
  have hp : 0 < (k : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hk0 _
  have hnode : airySite k = |airyZero k| / kappaComb := airySite_nodes (by omega)
  constructor
  · rw [hnode, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hκ.le
    have h := airyCft_abs_sq_ge hk2
    have hsq : ((k : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = (k : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]; norm_num
    have h2 : (5 / 2 * (k : ℝ) ^ (2 / 3 : ℝ)) ^ 2 ≤ |airyZero k| ^ 2 := by
      rw [sq_abs, mul_pow, hsq]; nlinarith only [h]
    exact (pow_le_pow_iff_left₀ (by positivity) (abs_nonneg _) (by norm_num)).mp h2
  · obtain ⟨hAi, -⟩ := airySite_close hk1
    have hr43 : (k : ℝ) ^ (-(4 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk1 (by norm_num)
    have hΦ : airySitePhi (k : ℝ) ≤ (k : ℝ) ^ (2 / 3 : ℝ) := by
      unfold airySitePhi
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h1 : (1 : ℝ) ≤ (k : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
    have h2 : airySite k - airySitePhi k ≤ 50000 * (k : ℝ) ^ (-(4 / 3) : ℝ) := (le_abs_self _).trans hAi
    nlinarith only [h2, hr43, hΦ, h1]

/-- `λ k^{2/3} ≤ (ν_0/k_tip)^{2/3}` for `k ≤ N_split`. -/
lemma lam_mul_rpow_le (P : CutoffParams) {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : k ≤ Nsplit P c) :
    lam c * (k : ℝ) ^ (2 / 3 : ℝ) ≤ (P.ν0 / kTip) ^ (2 / 3 : ℝ) := by
  have hkt := kTip_pos
  have hν := P.ν0_pos
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkN : (k : ℝ) ≤ P.ν0 * c :=
    (Nat.cast_le.mpr hk).trans (Nat.floor_le (by positivity))
  have hlam3 : lam c ^ 3 = 1 / (kTip * c) ^ 2 := lambdaComb_cube hc
  have hk3 : ((k : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (k : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk0]; norm_num
  have hu3 : ((P.ν0 / kTip) ^ (2 / 3 : ℝ)) ^ 3 = (P.ν0 / kTip) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hlam0 : 0 ≤ lam c := by unfold lam lambdaComb; positivity
  have hp0 : 0 ≤ (k : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hk0 _
  refine (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg (by positivity) _) (by norm_num : (3 : ℕ) ≠ 0)).mp ?_
  rw [mul_pow, hlam3, hk3, hu3, one_div_mul_eq_div, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : (k : ℝ) ^ 2 ≤ (P.ν0 * c) ^ 2 := pow_le_pow_left₀ hk0 hkN 2
  have h3 : 0 ≤ kTip ^ 2 := by positivity
  nlinarith only [h2, h3, mul_nonneg h3 (sq_nonneg c)]

/-- **The site `χ̃_k`, `2 ≤ k ≤ N_split`** over `D : OuterTipDatum`: `ξ_* < x`, `τ̂(x) = λ s_Ai(k)`, `x - ξ_* ≤ 2λ s_Ai(k) ≤ 4 (ν_0/k_tip)^{2/3}`
and `λ s_Ai(k)/(2(1+C_1)) ≤ x - ξ_*`. -/
theorem mid_pointOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P c →
      xiStar < chiTildeOf D P c k ∧ tauHatOf D P c (chiTildeOf D P c k) = lam c * airySite k ∧
      chiTildeOf D P c k - xiStar ≤ 2 * (lam c * airySite k) ∧
      lam c * airySite k / (2 * (1 + c1K0)) ≤ chiTildeOf D P c k - xiStar ∧
      lam c * airySite k ≤ 2 * (P.ν0 / kTip) ^ (2 / 3 : ℝ) ∧
      2 / 3 * (lam c * airySite k) ≤ langerTau (chiTildeOf D P c k) := by
  obtain ⟨c1t, hc1t, htinv⟩ := tauHatInvOf_spec D P
  obtain ⟨CΨ, hCΨ, hΨ⟩ := psiOf_bound D.toOuterStripDatum
  obtain ⟨cL, hcL, hL⟩ := lam_mul_large (4 * CΨ)
  obtain ⟨cs, hcs, hsm⟩ := lam_le_of_large (show 0 < 1 / 1000000 by norm_num)
  have hkt := kTip_pos
  have hC1 := c1K0_pos
  have hν0 := P.ν0_pos
  have hu0 : 0 < (P.ν0 / kTip) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨c3, hc3, h3⟩ := lam_le_of_large (show 0 < (P.ν0 / kTip) ^ (2 / 3 : ℝ) / 50000 by positivity)
  refine ⟨max (max (max c1t cL) (max cs c3)) ((16 * P.Kδ) ^ 2 + 1), ?_, fun c hc k hk2 hkN => ?_⟩
  · exact le_trans hc1t ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hct : c1t ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hc))
  have hcL' : cL ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hc))
  have hcs' : cs ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hc))
  have hc3' : c3 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hc))
  have hcK : (16 * P.Kδ) ^ 2 + 1 ≤ c := (le_max_right _ _).trans hc
  have hK := P.Kδ_pos
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hk0 : (0 : ℝ) < k := by linarith
  have hlamk := lam_mul_rpow_le P hc0 hkN
  have hr1 : lam c * (k : ℝ) ^ (2 / 3 : ℝ) ≤ (P.ν0 / kTip) ^ (2 / 3 : ℝ) := hlamk
  -- the Airy site
  obtain ⟨hAi, -⟩ := airySite_close hk1
  have hs34 := airySite_ge hk1
  have hΦ : airySitePhi (k : ℝ) ≤ (k : ℝ) ^ (2 / 3 : ℝ) := by
    unfold airySitePhi
    exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have hr43 : (k : ℝ) ^ (-(4 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk1 (by norm_num)
  have hsle : airySite k ≤ (k : ℝ) ^ (2 / 3 : ℝ) + 50000 := by
    have h2 : airySite k - airySitePhi k ≤ 50000 * (k : ℝ) ^ (-(4 / 3) : ℝ) := (le_abs_self _).trans hAi
    nlinarith only [h2, hr43, hΦ]
  have hlam3 : lam c ≤ (P.ν0 / kTip) ^ (2 / 3 : ℝ) / 50000 := h3 c hc3'
  have hlam4 : lam c ≤ 1 / 1000000 := hsm c hcs'
  have hlams : lam c * airySite k ≤ 2 * (P.ν0 / kTip) ^ (2 / 3 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hsle hlam0.le
    nlinarith only [this, hr1, hlam3]
  have hlams2 : lam c * airySite k ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hsle hlam0.le
    have h10 : (P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ 2 / 5 := by
      have hu3 : ((P.ν0 / kTip) ^ (2 / 3 : ℝ)) ^ 3 = (P.ν0 / kTip) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hq : P.ν0 / kTip ≤ 1 / 10 := by rw [div_le_iff₀ hkt]; linarith
      have hq2 : (P.ν0 / kTip) ^ 2 ≤ (1 / 10) ^ 2 := pow_le_pow_left₀ (by positivity) hq 2
      refine (pow_le_pow_iff_left₀ hu0.le (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)).mp ?_
      rw [hu3]; nlinarith only [hq2]
    nlinarith only [this, hr1, hlam4, h10]
  have hlams1 : 3 / 4 * lam c ≤ lam c * airySite k := by
    have := mul_le_mul_of_nonneg_left hs34 hlam0.le
    linarith only [this]
  -- unfold the taper
  have hNpos : (0 : ℝ) < (Nsplit P c : ℝ) := by
    have : 0 < Nsplit P c := by omega
    exact_mod_cast this
  have hkN' : (k : ℝ) ≤ (Nsplit P c : ℝ) := Nat.cast_le.mpr hkN
  have hθ : thetaCut ((k : ℝ) / (Nsplit P c : ℝ)) = 1 :=
    thetaCut_one_of_le ((div_le_one hNpos).mpr hkN')
  have hkle2 : (k : ℝ) ≤ 2 * (Nsplit P c : ℝ) := by linarith
  have hchi : chiTildeOf D P c k = tauHatInvOf D P c (lam c * airySite k) := by
    unfold chiTildeOf
    rw [ite_eq_left hkle2, hθ]; ring_nf
  obtain ⟨hx1, hx2, hx3⟩ := htinv c hct (lam c * airySite k) hlams1 hlams2
  rw [← hchi] at hx1 hx2 hx3
  have hxi : xiStar < chiTildeOf D P c k := by
    have : 0 < lam c / (4 * (1 + c1K0)) := by positivity
    linarith
  -- τ against τ̂
  have hdiff := tauHatOf_sub_tau_le D P hc0 hΨ (delta_pos P hc1').le (by
    have := delta_lt_quarter P (by linarith : (16 * P.Kδ) ^ 2 + 1 ≤ c); linarith) hxi
  have hcl : 4 * CΨ ≤ c * lam c := hL c hcL'
  have hΨc : CΨ / c ≤ lam c / 4 := by
    rw [div_le_iff₀ hc0]; nlinarith only [hcl]
  have hτlo : 4 / 5 * (chiTildeOf D P c k - xiStar) ≤ langerTau (chiTildeOf D P c k) :=
    langerTau_ge_lin hxi.le
  have hτhi : langerTau (chiTildeOf D P c k) ≤ lam c * airySite k + lam c / 4 := by
    have := (abs_le.mp hdiff).1
    linarith only [this, hx3, hΨc]
  have hτlo' : lam c * airySite k - lam c / 4 ≤ langerTau (chiTildeOf D P c k) := by
    have := (abs_le.mp hdiff).2
    linarith only [this, hx3, hΨc]
  have hx34 : lam c / 4 ≤ lam c * airySite k / 3 := by linarith only [hlams1]
  have h2 : lam c * airySite k * (2 / 3) ≤ langerTau (chiTildeOf D P c k) := by
    nlinarith only [hτlo', hx34]
  refine ⟨hxi, hx3, ?_, ?_, hlams, by linarith only [h2]⟩
  · -- x - ξ* ≤ (5/4)(λ s + λ/4) ≤ 2 λ s
    nlinarith only [hτlo, hτhi, hx34, hlams1, hlam0]
  · have hr : chiTildeOf D P c k - xiStar ≤ 1 := by linarith
    have := langerTau_le_lin hxi.le hr
    have hd0 : 0 ≤ chiTildeOf D P c k - xiStar := by linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [this, h2, hC1, hd0, mul_nonneg hC1.le hd0]

/-- **The site `χ̃_k`**, Virasoro instance of `mid_pointOf`. -/
theorem mid_point (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P c →
      xiStar < chiTilde P c k ∧ tauHat P c (chiTilde P c k) = lam c * airySite k ∧
      chiTilde P c k - xiStar ≤ 2 * (lam c * airySite k) ∧
      lam c * airySite k / (2 * (1 + c1K0)) ≤ chiTilde P c k - xiStar ∧
      lam c * airySite k ≤ 2 * (P.ν0 / kTip) ^ (2 / 3 : ℝ) ∧
      2 / 3 * (lam c * airySite k) ≤ langerTau (chiTilde P c k) := by
  obtain ⟨c1, hc1, h⟩ := mid_pointOf virasoroOuterTipDatum P hν
  refine ⟨max c1 1, hc1.trans (le_max_left _ _), fun c hc k hk2 hkN => ?_⟩
  have hc0 : 0 < c := by have := (le_max_right c1 1).trans hc; linarith
  have hk1 : (1 / 2 : ℝ) ≤ (k : ℝ) := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h c ((le_max_left _ _).trans hc) k hk2 hkN
  have ev := chiTildeOf_virasoro P c (k : ℝ) (chiSh_spec_half P hc0 hk1).1.le
  rw [ev] at e1 e2 e3 e4 e6
  rw [tauHatOf_virasoro P c (by linarith [xiStar_pos])] at e2
  exact ⟨e1, e2, e3, e4, e5, e6⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.mid_pointOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_pointOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
