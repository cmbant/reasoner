module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceFKTaylor
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TipLin
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Tilde
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Sigma

/-!
# FIVE-U package E7, part 83: the linear moment of `τ̂` for all sites `k ≤ 2N` (item (A), sums)

`tilde_site_defect`: for `2 ≤ k ≤ 2N_split`, `|τ̂(χ̃_k) - λ s_Ai(k)| ≤ A λ c^{-4/3}`; indeed `τ̂(χ̃_k) = R + θ (λ s_Ai - R)` with `R = τ̂(χ^sh_k)`,
`θ = θ(k/N) = 1` for `k ≤ N`, and for `k > N ≥ ν_0 c/2` the difference is `λ(|σ̂(χ^sh_k) - Φ_k| + |Φ_k - s_Ai(k)|) ≲ λ(c^{-2/3} k^{-2/3} + k^{-4/3})`.
`tip_linear_moment_ext`: `tip_linear_moment` for the last site `K = 2 N_split`:
`τ̂(χ'_1) + 2 Σ_{k=2}^{2N} τ̂(χ̃_k) - ∫_{(ξ_*, χ^sh_1]} 2M_c' τ̂ - 2 ∫_1^{2N+1/2} τ̂(χ^sh_a) da = -λ|a_1|/κ + λ d/κ + O(1/c)`.
Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE6 FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.FiveTerm.UpperE2 FormalResearch.ModularBootstrap.Upper.Comb

lemma rpow_neg_le_of_ge {m c x p : ℝ} (hm : 0 < m) (hc : 0 < c) (hp : 0 ≤ p) (hx : m * c ≤ x) :
    x ^ (-p) ≤ m ^ (-p) * c ^ (-p) := by
  have h0 : 0 < m * c := by positivity
  calc x ^ (-p) ≤ (m * c) ^ (-p) := Real.rpow_le_rpow_of_nonpos h0 hx (by linarith)
    _ = _ := Real.mul_rpow hm.le hc.le

/-- `N_split ≥ ν_0 c / 2` for `c ≥ 2/ν_0`. -/
lemma nsplit_ge_half (P : CutoffParams) {c : ℝ} (hc : 2 / P.ν0 ≤ c) : P.ν0 / 2 * c ≤ (Nsplit P c : ℝ) := by
  have hν0 := P.ν0_pos
  have h2 : 2 ≤ P.ν0 * c := by
    rw [div_le_iff₀ hν0] at hc; linarith
  have h1 := Nat.lt_floor_add_one (P.ν0 * c)
  have : (Nsplit P c : ℝ) = (⌊P.ν0 * c⌋₊ : ℝ) := rfl
  rw [this]; linarith

/-- **Site defect**: `|τ̂(χ̃_k) - λ s_Ai(k)| ≤ A λ c^{-4/3}` for `2 ≤ k ≤ 2 N_split`. -/
theorem tilde_site_defect (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ A c1 : ℝ, 0 ≤ A ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P c →
      |tauHat P c (chiTilde P c k) - lam c * airySite k| ≤ A * lam c * c ^ (-(4 / 3) : ℝ) := by
  obtain ⟨B, Kw, hB, hKw, c1t, hc1t, htd⟩ := tilde_derivs P hν
  obtain ⟨Cq, hCq, c1e, hc1e, herr⟩ := sigmaHat_site_error P
  have hν0 := P.ν0_pos
  set m : ℝ := P.ν0 / 2 with hm
  have hm0 : 0 < m := by positivity
  refine ⟨Cq * m ^ (-(2 / 3) : ℝ) + 50000 * m ^ (-(4 / 3) : ℝ), max (max c1t c1e) (2 / P.ν0),
    by positivity, le_trans hc1t ((le_max_left _ _).trans (le_max_left _ _)), fun c hc k hk2 hkN => ?_⟩
  have hct : c1t ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hce : c1e ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcν : 2 / P.ν0 ≤ c := (le_max_right _ _).trans hc
  have hc1 : 1 ≤ c := le_trans hc1e hce
  have hc0 : 0 < c := by linarith
  have hl0 : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hkN' : (k : ℝ) ≤ 2 * (Nsplit P c : ℝ) := by exact_mod_cast hkN
  obtain ⟨t1, t2, t3, -, -, hchi⟩ := htd c hct
  have hS := (hchi (k : ℝ) hk1 hkN').2.2.1
  rw [hS]
  have hNn : (0 : ℝ) < (Nsplit P c : ℝ) := by
    have h := nsplit_ge_half P hcν
    rw [← hm] at h
    have : 0 < m * c := by positivity
    linarith
  have hrhs : 0 ≤ (Cq * m ^ (-(2 / 3) : ℝ) + 50000 * m ^ (-(4 / 3) : ℝ)) * lam c * c ^ (-(4 / 3) : ℝ) := by
    have := Real.rpow_nonneg hc0.le (-(4 / 3) : ℝ); positivity
  by_cases hkn : (k : ℝ) ≤ (Nsplit P c : ℝ)
  · have hth : thS (Nsplit P c : ℝ) (k : ℝ) = 1 := by
      unfold thS; exact thetaCut_one_of_le ((div_le_one hNn).mpr hkn)
    have : Sfun P c (k : ℝ) - lam c * airySite k = 0 := by
      unfold Sfun Gfun; rw [hth]; ring
    rw [this, abs_zero]; exact hrhs
  · rw [not_le] at hkn
    obtain ⟨hs0, hs1⟩ := herr c hce (k : ℝ) hk1
    have hcl := (airySite_close (t := (k : ℝ)) hk1).1
    have hθ0 : 0 ≤ thS (Nsplit P c : ℝ) (k : ℝ) := (thetaCut_mem' _).1
    have hθ1 : thS (Nsplit P c : ℝ) (k : ℝ) ≤ 1 := (thetaCut_mem' _).2
    have hmk : m * c ≤ (k : ℝ) := by
      have h := nsplit_ge_half P hcν
      rw [← hm] at h; linarith
    have e1 : (k : ℝ) ^ (-(2 / 3) : ℝ) ≤ m ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ) :=
      rpow_neg_le_of_ge hm0 hc0 (by norm_num) hmk
    have e2 : (k : ℝ) ^ (-(4 / 3) : ℝ) ≤ m ^ (-(4 / 3) : ℝ) * c ^ (-(4 / 3) : ℝ) :=
      rpow_neg_le_of_ge hm0 hc0 (by norm_num) hmk
    have hcc : c ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ) = c ^ (-(4 / 3) : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    have hc23 := Real.rpow_nonneg hc0.le (-(2 / 3) : ℝ)
    have hm23 := Real.rpow_nonneg hm0.le (-(2 / 3) : ℝ)
    have hsig : |sigmaHat P c (chiSh P c (k : ℝ)) - airySite (k : ℝ)| ≤
        (Cq * m ^ (-(2 / 3) : ℝ) + 50000 * m ^ (-(4 / 3) : ℝ)) * c ^ (-(4 / 3) : ℝ) := by
      have h1 : |sigmaHat P c (chiSh P c (k : ℝ)) - airySite (k : ℝ)| ≤
          |sigmaHat P c (chiSh P c (k : ℝ)) - airySitePhi (k : ℝ)| + |airySite (k : ℝ) - airySitePhi (k : ℝ)| := by
        have := abs_sub_le (sigmaHat P c (chiSh P c (k : ℝ))) (airySitePhi (k : ℝ)) (airySite (k : ℝ))
        rw [abs_sub_comm (airySitePhi (k : ℝ)) (airySite (k : ℝ))] at this
        exact this
      have h2 : Cq * c ^ (-(2 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) ≤ Cq * m ^ (-(2 / 3) : ℝ) * c ^ (-(4 / 3) : ℝ) := by
        rw [← hcc]
        calc Cq * c ^ (-(2 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) ≤
            Cq * c ^ (-(2 / 3) : ℝ) * (m ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ)) :=
              mul_le_mul_of_nonneg_left e1 (by positivity)
          _ = _ := by ring
      have h3 : 50000 * (k : ℝ) ^ (-(4 / 3) : ℝ) ≤ 50000 * m ^ (-(4 / 3) : ℝ) * c ^ (-(4 / 3) : ℝ) := by
        nlinarith only [e2]
      nlinarith only [h1, hs1, hcl, h2, h3]
    have hR : tauHat P c (chiSh P c (k : ℝ)) = lam c * sigmaHat P c (chiSh P c (k : ℝ)) := by
      unfold sigmaHat; field_simp
    have hid : Sfun P c (k : ℝ) - lam c * airySite k =
        (1 - thS (Nsplit P c : ℝ) (k : ℝ)) * (lam c * (sigmaHat P c (chiSh P c (k : ℝ)) - airySite (k : ℝ))) := by
      unfold Sfun Gfun Rfun
      rw [hR]; ring
    rw [hid, abs_mul, abs_mul, abs_of_pos hl0, abs_of_nonneg (by linarith : 0 ≤ 1 - thS (Nsplit P c : ℝ) (k : ℝ))]
    have h1θ : 1 - thS (Nsplit P c : ℝ) (k : ℝ) ≤ 1 := by linarith
    calc (1 - thS (Nsplit P c : ℝ) (k : ℝ)) * (lam c * |sigmaHat P c (chiSh P c (k : ℝ)) - airySite (k : ℝ)|)
        ≤ 1 * (lam c * ((Cq * m ^ (-(2 / 3) : ℝ) + 50000 * m ^ (-(4 / 3) : ℝ)) * c ^ (-(4 / 3) : ℝ))) :=
          mul_le_mul h1θ (mul_le_mul_of_nonneg_left hsig hl0.le) (by positivity) zero_le_one
      _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tilde_site_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tilde_site_defect

/-- **Claim S2L for all sites `k ≤ 2N_split`**. -/
theorem tip_linear_moment_ext (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ Cl c1 : ℝ, 0 ≤ Cl ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 →
      |(tauHat P c (chi1 P c d) + 2 * ∑ k ∈ Finset.Icc 2 (2 * Nsplit P c), tauHat P c (chiTilde P c k) -
          (∫ y in Ioc xiStar (chiSh P c 1), 2 * deriv (Mc P c) y * tauHat P c y) -
          2 * ∫ a in (1 : ℝ)..(2 * (Nsplit P c : ℝ) + 1 / 2), tauHat P c (chiSh P c a)) -
        (-(lam c * |airyZero 1| / kappaComb) + lam c * d / kappaComb)| ≤ Cl * c⁻¹ := by
  obtain ⟨Ct, c1t, hCt, hc1t, htip⟩ := tip_tauhat P
  obtain ⟨Cs, c1s, hCs, hc1s, hcur⟩ := tauHat_curve_int P
  obtain ⟨Cm, hCm⟩ := airyLinearMoment
  obtain ⟨c1i, hc1i, hinv⟩ := tauHatInv_spec P
  obtain ⟨A, c1a, hA, hc1a, hdef⟩ := tilde_site_defect P hν
  obtain ⟨c1l, hc1l, hlams⟩ := UpperE1.lam_le_of_large (ε := 1 / 2) (by norm_num)
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  have hKd := P.Kδ_pos
  set Nn2 : ℝ := 3 * max 1 P.ν0 with hNn2
  have hNn2' : 1 ≤ Nn2 := by
    have : 1 ≤ max 1 P.ν0 := le_max_left _ _
    linarith
  have hNnν : P.ν0 ≤ max 1 P.ν0 := le_max_right _ _
  set k23 : ℝ := kTip ^ (-(2 / 3) : ℝ) with hk23
  have hk23p : 0 < k23 := Real.rpow_pos_of_pos hk _
  set M : ℝ := 1 / P.ν0 + 1 with hM
  have hM1 : 1 ≤ M := by have : 0 < 1 / P.ν0 := by positivity
                         linarith
  refine ⟨|Cm| * M * k23 + Ct + 6 * Cs * Nn2 * k23 + 4 * P.ν0 * A * k23,
    max (max (max c1t c1s) (max c1i c1a)) (max c1l (max ((16 * P.Kδ) ^ 2 + 1) (max (20 / kTip) (2 / P.ν0)))),
    by positivity, ?_, fun c hc d hd => ?_⟩
  · exact hc1t.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hct, hcs⟩, hci, hca⟩, hcl, hc4, hc20, hcν⟩ := hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hkc20 : 20 ≤ kTip * c := by
    rw [div_le_iff₀ hk] at hc20; linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  have hlam1 : lam c ≤ 1 / 2 := hlams c hcl
  have hNr : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hNg := nsplit_ge_half P hcν
  have hN1 : (1 : ℝ) ≤ (Nsplit P c : ℝ) := by
    have h2 : 2 ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hcν; linarith
    linarith
  have hN1' : 1 ≤ Nsplit P c := by exact_mod_cast hN1
  set K : ℕ := 2 * Nsplit P c with hKdef
  have hKr : (K : ℝ) = 2 * (Nsplit P c : ℝ) := by rw [hKdef]; push_cast; ring
  have hKe : (K : ℝ) + 1 / 2 = 2 * (Nsplit P c : ℝ) + 1 / 2 := by rw [hKr]
  rw [← hKe]
  have hK2 : 2 ≤ K := by omega
  have hKc : c ≤ M * K := by
    have h1 : c ≤ 2 / P.ν0 * (Nsplit P c : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hν0]; nlinarith only [hNg, hν0, hc0]
    have h2 : 2 / P.ν0 * (Nsplit P c : ℝ) = 1 / P.ν0 * K := by rw [hKr]; ring
    have h3 : 1 / P.ν0 * (K : ℝ) ≤ M * K := by
      rw [hM]; have : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      nlinarith
    linarith
  have hν10 : P.ν0 * c ≤ kTip * c / 10 := by
    have := mul_le_mul_of_nonneg_right hν hc0.le
    linarith
  have hb1 : (1 : ℝ) ≤ (K : ℝ) + 1 / 2 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    linarith
  have hbc : (K : ℝ) + 1 / 2 ≤ kTip / 4 * c := by
    nlinarith only [hKr, hNr, hν10, hkc20, hk, hc0]
  -- the first site
  obtain ⟨ha1, ha2⟩ := airyZero_one
  obtain ⟨hκ1, hκ2⟩ := kappaComb_bounds
  have habs : |airyZero 1| = -airyZero 1 := abs_of_neg (by linarith)
  have hd2 := abs_le.mp hd
  have hlev1 : 3 / 4 ≤ (|airyZero 1| + d) / kappaComb := by
    rw [le_div_iff₀ kappaComb_pos, habs]; nlinarith
  have hlev2 : (|airyZero 1| + d) / kappaComb ≤ 1 := by
    rw [div_le_iff₀ kappaComb_pos, habs]; nlinarith
  have hs1 : 3 / 4 * lam c ≤ lam c * (|airyZero 1| + d) / kappaComb := by
    rw [mul_div_assoc]; linarith only [mul_le_mul_of_nonneg_left hlev1 hlam0.le]
  have hs2 : lam c * (|airyZero 1| + d) / kappaComb ≤ 1 / 2 := by
    rw [mul_div_assoc]; linarith only [mul_le_mul_of_nonneg_left hlev2 hlam0.le, hlam1]
  have hchi1 : tauHat P c (chi1 P c d) = lam c * (|airyZero 1| + d) / kappaComb :=
    (hinv c hci _ hs1 hs2).2.2
  -- the comb sites: `τ̂(χ̃_k) = λ |a_k|/κ + D_k`
  set Dk : ℕ → ℝ := fun k => tauHat P c (chiTilde P c k) - lam c * airySite k with hDk
  have hsites : ∑ k ∈ Finset.Icc 2 K, tauHat P c (chiTilde P c k) =
      lam c * ∑ k ∈ Finset.Icc 2 K, |airyZero k| / kappaComb + ∑ k ∈ Finset.Icc 2 K, Dk k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk' => ?_
    obtain ⟨hk2, -⟩ := Finset.mem_Icc.mp hk'
    rw [← airySite_nodes (by omega : 1 ≤ k)]
    simp only [hDk]; ring
  have hDsum : |∑ k ∈ Finset.Icc 2 K, Dk k| ≤ (2 * (Nsplit P c : ℝ)) * (A * lam c * c ^ (-(4 / 3) : ℝ)) := by
    have hpt : ∀ k ∈ Finset.Icc 2 K, |Dk k| ≤ A * lam c * c ^ (-(4 / 3) : ℝ) := fun k hk' => by
      obtain ⟨hk2, hkK⟩ := Finset.mem_Icc.mp hk'
      exact hdef c hca k hk2 hkK
    have hcard : ((Finset.Icc 2 K).card : ℝ) ≤ 2 * (Nsplit P c : ℝ) := by
      rw [Nat.card_Icc, ← hKr]
      have : K + 1 - 2 ≤ K := by omega
      exact_mod_cast this
    have hnn : 0 ≤ A * lam c * c ^ (-(4 / 3) : ℝ) := by
      have := Real.rpow_nonneg hc0.le (-(4 / 3) : ℝ); positivity
    calc |∑ k ∈ Finset.Icc 2 K, Dk k| ≤ ∑ k ∈ Finset.Icc 2 K, |Dk k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 2 K, A * lam c * c ^ (-(4 / 3) : ℝ) := Finset.sum_le_sum hpt
      _ = ((Finset.Icc 2 K).card : ℝ) * (A * lam c * c ^ (-(4 / 3) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hnn
  -- the tip and the curve
  obtain ⟨-, hI⟩ := htip c hct
  obtain ⟨hIIcur, hcur'⟩ := hcur c hcs ((K : ℝ) + 1 / 2) hb1 hbc
  set I := ∫ y in Ioc xiStar (chiSh P c 1), 2 * deriv (Mc P c) y * tauHat P c y with hIdef
  set Jt := ∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), tauHat P c (chiSh P c a) with hJt
  set J := ∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), (a - 1 / 4) ^ (2 / 3 : ℝ) with hJ
  -- the Airy moment
  have hAiry := hCm K (by omega)
  have hsplit : ∫ a in (1 / 4 : ℝ)..((K : ℝ) + 1 / 2), (a - 1 / 4) ^ (2 / 3 : ℝ) =
      9 / 20 * (3 / 4 : ℝ) ^ (2 / 3 : ℝ) + J := by
    have hΦc : Continuous (fun a : ℝ => (a - 1 / 4) ^ (2 / 3 : ℝ)) :=
      (continuous_id.sub continuous_const).rpow_const (fun _ => Or.inr (by norm_num))
    rw [← int_phi_tip, hJ, intervalIntegral.integral_add_adjacent_intervals (hΦc.intervalIntegrable _ _)
      (hΦc.intervalIntegrable _ _)]
  rw [hsplit, Icc_one_eq K (by omega), Finset.sum_insert (by simp)] at hAiry
  set S2 := ∑ k ∈ Finset.Icc 2 K, |airyZero k| / kappaComb with hS2
  set MK := 2 * (|airyZero 1| / kappaComb + S2) - 2 * (9 / 20 * (3 / 4 : ℝ) ^ (2 / 3 : ℝ) + J) with hMK
  have hMKb : |MK| ≤ Cm * (K : ℝ) ^ (-(1 / 3) : ℝ) := by
    exact hAiry
  set DS := ∑ k ∈ Finset.Icc 2 K, Dk k with hDS
  -- the identity
  have hid : (tauHat P c (chi1 P c d) + 2 * ∑ k ∈ Finset.Icc 2 K, tauHat P c (chiTilde P c k) - I - 2 * Jt) -
      (-(lam c * |airyZero 1| / kappaComb) + lam c * d / kappaComb) =
      lam c * MK - (I - 9 / 10 * lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ)) -
        2 * (Jt - lam c * J) + 2 * DS := by
    rw [hchi1, hsites, hMK]
    field_simp
    ring
  rw [hid]
  -- bounds
  have e1 : |lam c * MK| ≤ |Cm| * M * k23 * c⁻¹ :=
    moment_err hlam0 hc0 hM1 (by linarith) hKc hMKb (lam_mul_cm13 hc0)
  have hKb : (K : ℝ) + 1 / 2 ≤ Nn2 * c := by
    have : P.ν0 * c ≤ max 1 P.ν0 * c := mul_le_mul_of_nonneg_right hNnν hc0.le
    have h2 : (1 : ℝ) / 2 ≤ max 1 P.ν0 * c := by
      have : (1 : ℝ) ≤ max 1 P.ν0 := le_max_left _ _
      nlinarith only [this, hc1']
    rw [hNn2, hKr]; nlinarith only [this, h2, hNr]
  have e2 : 2 * |Jt - lam c * J| ≤ 6 * Cs * Nn2 * k23 * c⁻¹ :=
    curve_err hlam0 hc0 hCs hNn2' hb1 hKb hcur' (lam_mul_cm13 hc0)
  have hc43 : c * c ^ (-(4 / 3) : ℝ) = c ^ (-(1 / 3) : ℝ) := by
    calc c * c ^ (-(4 / 3) : ℝ) = c ^ (1 : ℝ) * c ^ (-(4 / 3) : ℝ) := by rw [Real.rpow_one]
      _ = c ^ ((1 : ℝ) + (-(4 / 3))) := (Real.rpow_add hc0 _ _).symm
      _ = _ := by norm_num
  have e3 : 2 * |DS| ≤ 4 * P.ν0 * A * k23 * c⁻¹ := by
    have h1 : 2 * |DS| ≤ 2 * ((2 * (Nsplit P c : ℝ)) * (A * lam c * c ^ (-(4 / 3) : ℝ))) :=
      mul_le_mul_of_nonneg_left hDsum (by norm_num)
    have h2 : (Nsplit P c : ℝ) * (A * lam c * c ^ (-(4 / 3) : ℝ)) ≤
        P.ν0 * c * (A * lam c * c ^ (-(4 / 3) : ℝ)) :=
      mul_le_mul_of_nonneg_right hNr (by have := Real.rpow_nonneg hc0.le (-(4 / 3) : ℝ); positivity)
    have h3 : P.ν0 * c * (A * lam c * c ^ (-(4 / 3) : ℝ)) = P.ν0 * A * (lam c * c ^ (-(1 / 3) : ℝ)) := by
      rw [← hc43]; ring
    rw [lam_mul_cm13 hc0] at h3
    nlinarith only [h1, h2, h3]
  have h4 := add_le_add (add_le_add (add_le_add e1 hI) e2) e3
  have h5 : |lam c * MK - (I - 9 / 10 * lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ)) - 2 * (Jt - lam c * J) + 2 * DS| ≤
      |lam c * MK| + |I - 9 / 10 * lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ)| + 2 * |Jt - lam c * J| + 2 * |DS| := by
    have := abs_sub_sub_two_le (lam c * MK) (I - 9 / 10 * lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ)) (Jt - lam c * J)
    have h6 := abs_add_le (lam c * MK - (I - 9 / 10 * lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ)) - 2 * (Jt - lam c * J)) (2 * DS)
    have h7 : |2 * DS| = 2 * |DS| := by rw [abs_mul, abs_two]
    linarith only [this, h6, h7]
  calc _ ≤ _ := h5
    _ ≤ _ := h4
    _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tip_linear_moment_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_linear_moment_ext

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **Site defect**: `|τ̂(χ̃_k) - λ s_Ai(k)| ≤ A λ c^{-4/3}` for `2 ≤ k ≤ 2 N_split`. -/
theorem tilde_site_defectOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ A c1 : ℝ, 0 ≤ A ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P c →
      |tauHatOf D P c (chiTildeOf D P c k) - lam c * airySite k| ≤ A * lam c * c ^ (-(4 / 3) : ℝ) := by
  obtain ⟨B, Kw, hB, hKw, c1t, hc1t, htd⟩ := tilde_derivsOf D P hν
  obtain ⟨Cq, hCq, c1e, hc1e, herr⟩ := sigmaHatOf_site_error D P
  have hν0 := P.ν0_pos
  set m : ℝ := P.ν0 / 2 with hm
  have hm0 : 0 < m := by positivity
  refine ⟨Cq * m ^ (-(2 / 3) : ℝ) + 50000 * m ^ (-(4 / 3) : ℝ), max (max c1t c1e) (2 / P.ν0),
    by positivity, le_trans hc1t ((le_max_left _ _).trans (le_max_left _ _)), fun c hc k hk2 hkN => ?_⟩
  have hct : c1t ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hce : c1e ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcν : 2 / P.ν0 ≤ c := (le_max_right _ _).trans hc
  have hc1 : 1 ≤ c := le_trans hc1e hce
  have hc0 : 0 < c := by linarith
  have hl0 : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hkN' : (k : ℝ) ≤ 2 * (Nsplit P c : ℝ) := by exact_mod_cast hkN
  obtain ⟨t1, t2, t3, -, -, hchi⟩ := htd c hct
  have hS := (hchi (k : ℝ) hk1 hkN').2.2.1
  rw [hS]
  have hNn : (0 : ℝ) < (Nsplit P c : ℝ) := by
    have h := nsplit_ge_half P hcν
    rw [← hm] at h
    have : 0 < m * c := by positivity
    linarith
  have hrhs : 0 ≤ (Cq * m ^ (-(2 / 3) : ℝ) + 50000 * m ^ (-(4 / 3) : ℝ)) * lam c * c ^ (-(4 / 3) : ℝ) := by
    have := Real.rpow_nonneg hc0.le (-(4 / 3) : ℝ); positivity
  by_cases hkn : (k : ℝ) ≤ (Nsplit P c : ℝ)
  · have hth : thS (Nsplit P c : ℝ) (k : ℝ) = 1 := by
      unfold thS; exact thetaCut_one_of_le ((div_le_one hNn).mpr hkn)
    have : SfunOf D P c (k : ℝ) - lam c * airySite k = 0 := by
      unfold SfunOf GfunOf; rw [hth]; ring
    rw [this, abs_zero]; exact hrhs
  · rw [not_le] at hkn
    obtain ⟨hs0, hs1⟩ := herr c hce (k : ℝ) hk1
    have hcl := (airySite_close (t := (k : ℝ)) hk1).1
    have hθ0 : 0 ≤ thS (Nsplit P c : ℝ) (k : ℝ) := (thetaCut_mem' _).1
    have hθ1 : thS (Nsplit P c : ℝ) (k : ℝ) ≤ 1 := (thetaCut_mem' _).2
    have hmk : m * c ≤ (k : ℝ) := by
      have h := nsplit_ge_half P hcν
      rw [← hm] at h; linarith
    have e1 : (k : ℝ) ^ (-(2 / 3) : ℝ) ≤ m ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ) :=
      rpow_neg_le_of_ge hm0 hc0 (by norm_num) hmk
    have e2 : (k : ℝ) ^ (-(4 / 3) : ℝ) ≤ m ^ (-(4 / 3) : ℝ) * c ^ (-(4 / 3) : ℝ) :=
      rpow_neg_le_of_ge hm0 hc0 (by norm_num) hmk
    have hcc : c ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ) = c ^ (-(4 / 3) : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    have hc23 := Real.rpow_nonneg hc0.le (-(2 / 3) : ℝ)
    have hm23 := Real.rpow_nonneg hm0.le (-(2 / 3) : ℝ)
    have hsig : |sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c (k : ℝ)) - airySite (k : ℝ)| ≤
        (Cq * m ^ (-(2 / 3) : ℝ) + 50000 * m ^ (-(4 / 3) : ℝ)) * c ^ (-(4 / 3) : ℝ) := by
      have h1 : |sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c (k : ℝ)) - airySite (k : ℝ)| ≤
          |sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c (k : ℝ)) - airySitePhi (k : ℝ)| + |airySite (k : ℝ) - airySitePhi (k : ℝ)| := by
        have := abs_sub_le (sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c (k : ℝ))) (airySitePhi (k : ℝ)) (airySite (k : ℝ))
        rw [abs_sub_comm (airySitePhi (k : ℝ)) (airySite (k : ℝ))] at this
        exact this
      have h2 : Cq * c ^ (-(2 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) ≤ Cq * m ^ (-(2 / 3) : ℝ) * c ^ (-(4 / 3) : ℝ) := by
        rw [← hcc]
        calc Cq * c ^ (-(2 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) ≤
            Cq * c ^ (-(2 / 3) : ℝ) * (m ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ)) :=
              mul_le_mul_of_nonneg_left e1 (by positivity)
          _ = _ := by ring
      have h3 : 50000 * (k : ℝ) ^ (-(4 / 3) : ℝ) ≤ 50000 * m ^ (-(4 / 3) : ℝ) * c ^ (-(4 / 3) : ℝ) := by
        nlinarith only [e2]
      nlinarith only [h1, hs1, hcl, h2, h3]
    have hR : tauHatOf D P c (chiShOf D.toOuterStripDatum P c (k : ℝ)) = lam c * sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c (k : ℝ)) := by
      unfold sigmaHatOf; field_simp
    have hid : SfunOf D P c (k : ℝ) - lam c * airySite k =
        (1 - thS (Nsplit P c : ℝ) (k : ℝ)) * (lam c * (sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c (k : ℝ)) - airySite (k : ℝ))) := by
      unfold SfunOf GfunOf RfunOf
      rw [hR]; ring
    rw [hid, abs_mul, abs_mul, abs_of_pos hl0, abs_of_nonneg (by linarith : 0 ≤ 1 - thS (Nsplit P c : ℝ) (k : ℝ))]
    have h1θ : 1 - thS (Nsplit P c : ℝ) (k : ℝ) ≤ 1 := by linarith
    calc (1 - thS (Nsplit P c : ℝ) (k : ℝ)) * (lam c * |sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c (k : ℝ)) - airySite (k : ℝ)|)
        ≤ 1 * (lam c * ((Cq * m ^ (-(2 / 3) : ℝ) + 50000 * m ^ (-(4 / 3) : ℝ)) * c ^ (-(4 / 3) : ℝ))) :=
          mul_le_mul h1θ (mul_le_mul_of_nonneg_left hsig hl0.le) (by positivity) zero_le_one
      _ = _ := by ring


/-- **Claim S2L for all sites `k ≤ 2N_split`**. -/
theorem tip_linear_moment_extOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ Cl c1 : ℝ, 0 ≤ Cl ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 →
      |(tauHatOf D P c (chi1Of D P c d) + 2 * ∑ k ∈ Finset.Icc 2 (2 * Nsplit P c), tauHatOf D P c (chiTildeOf D P c k) -
          (∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1), 2 * deriv (McOf D.toOuterStripDatum P c) y * tauHatOf D P c y) -
          2 * ∫ a in (1 : ℝ)..(2 * (Nsplit P c : ℝ) + 1 / 2), tauHatOf D P c (chiShOf D.toOuterStripDatum P c a)) -
        (-(lam c * |airyZero 1| / kappaComb) + lam c * d / kappaComb)| ≤ Cl * c⁻¹ := by
  obtain ⟨Ct, c1t, hCt, hc1t, htip⟩ := tip_tauhatOf D P
  obtain ⟨Cs, c1s, hCs, hc1s, hcur⟩ := tauHatOf_curve_int D P
  obtain ⟨Cm, hCm⟩ := airyLinearMoment
  obtain ⟨c1i, hc1i, hinv⟩ := tauHatInvOf_spec D P
  obtain ⟨A, c1a, hA, hc1a, hdef⟩ := tilde_site_defectOf D P hν
  obtain ⟨c1l, hc1l, hlams⟩ := UpperE1.lam_le_of_large (ε := 1 / 2) (by norm_num)
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  have hKd := P.Kδ_pos
  set Nn2 : ℝ := 3 * max 1 P.ν0 with hNn2
  have hNn2' : 1 ≤ Nn2 := by
    have : 1 ≤ max 1 P.ν0 := le_max_left _ _
    linarith
  have hNnν : P.ν0 ≤ max 1 P.ν0 := le_max_right _ _
  set k23 : ℝ := kTip ^ (-(2 / 3) : ℝ) with hk23
  have hk23p : 0 < k23 := Real.rpow_pos_of_pos hk _
  set M : ℝ := 1 / P.ν0 + 1 with hM
  have hM1 : 1 ≤ M := by have : 0 < 1 / P.ν0 := by positivity
                         linarith
  refine ⟨|Cm| * M * k23 + Ct + 6 * Cs * Nn2 * k23 + 4 * P.ν0 * A * k23,
    max (max (max c1t c1s) (max c1i c1a)) (max c1l (max ((16 * P.Kδ) ^ 2 + 1) (max (20 / kTip) (2 / P.ν0)))),
    by positivity, ?_, fun c hc d hd => ?_⟩
  · exact hc1t.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hct, hcs⟩, hci, hca⟩, hcl, hc4, hc20, hcν⟩ := hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hkc20 : 20 ≤ kTip * c := by
    rw [div_le_iff₀ hk] at hc20; linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  have hlam1 : lam c ≤ 1 / 2 := hlams c hcl
  have hNr : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hNg := nsplit_ge_half P hcν
  have hN1 : (1 : ℝ) ≤ (Nsplit P c : ℝ) := by
    have h2 : 2 ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hcν; linarith
    linarith
  have hN1' : 1 ≤ Nsplit P c := by exact_mod_cast hN1
  set K : ℕ := 2 * Nsplit P c with hKdef
  have hKr : (K : ℝ) = 2 * (Nsplit P c : ℝ) := by rw [hKdef]; push_cast; ring
  have hKe : (K : ℝ) + 1 / 2 = 2 * (Nsplit P c : ℝ) + 1 / 2 := by rw [hKr]
  rw [← hKe]
  have hK2 : 2 ≤ K := by omega
  have hKc : c ≤ M * K := by
    have h1 : c ≤ 2 / P.ν0 * (Nsplit P c : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hν0]; nlinarith only [hNg, hν0, hc0]
    have h2 : 2 / P.ν0 * (Nsplit P c : ℝ) = 1 / P.ν0 * K := by rw [hKr]; ring
    have h3 : 1 / P.ν0 * (K : ℝ) ≤ M * K := by
      rw [hM]; have : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      nlinarith
    linarith
  have hν10 : P.ν0 * c ≤ kTip * c / 10 := by
    have := mul_le_mul_of_nonneg_right hν hc0.le
    linarith
  have hb1 : (1 : ℝ) ≤ (K : ℝ) + 1 / 2 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    linarith
  have hbc : (K : ℝ) + 1 / 2 ≤ kTip / 4 * c := by
    nlinarith only [hKr, hNr, hν10, hkc20, hk, hc0]
  -- the first site
  obtain ⟨ha1, ha2⟩ := airyZero_one
  obtain ⟨hκ1, hκ2⟩ := kappaComb_bounds
  have habs : |airyZero 1| = -airyZero 1 := abs_of_neg (by linarith)
  have hd2 := abs_le.mp hd
  have hlev1 : 3 / 4 ≤ (|airyZero 1| + d) / kappaComb := by
    rw [le_div_iff₀ kappaComb_pos, habs]; nlinarith
  have hlev2 : (|airyZero 1| + d) / kappaComb ≤ 1 := by
    rw [div_le_iff₀ kappaComb_pos, habs]; nlinarith
  have hs1 : 3 / 4 * lam c ≤ lam c * (|airyZero 1| + d) / kappaComb := by
    rw [mul_div_assoc]; linarith only [mul_le_mul_of_nonneg_left hlev1 hlam0.le]
  have hs2 : lam c * (|airyZero 1| + d) / kappaComb ≤ 1 / 2 := by
    rw [mul_div_assoc]; linarith only [mul_le_mul_of_nonneg_left hlev2 hlam0.le, hlam1]
  have hchi1 : tauHatOf D P c (chi1Of D P c d) = lam c * (|airyZero 1| + d) / kappaComb :=
    (hinv c hci _ hs1 hs2).2.2
  -- the comb sites: `τ̂(χ̃_k) = λ |a_k|/κ + D_k`
  set Dk : ℕ → ℝ := fun k => tauHatOf D P c (chiTildeOf D P c k) - lam c * airySite k with hDk
  have hsites : ∑ k ∈ Finset.Icc 2 K, tauHatOf D P c (chiTildeOf D P c k) =
      lam c * ∑ k ∈ Finset.Icc 2 K, |airyZero k| / kappaComb + ∑ k ∈ Finset.Icc 2 K, Dk k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk' => ?_
    obtain ⟨hk2, -⟩ := Finset.mem_Icc.mp hk'
    rw [← airySite_nodes (by omega : 1 ≤ k)]
    simp only [hDk]; ring
  have hDsum : |∑ k ∈ Finset.Icc 2 K, Dk k| ≤ (2 * (Nsplit P c : ℝ)) * (A * lam c * c ^ (-(4 / 3) : ℝ)) := by
    have hpt : ∀ k ∈ Finset.Icc 2 K, |Dk k| ≤ A * lam c * c ^ (-(4 / 3) : ℝ) := fun k hk' => by
      obtain ⟨hk2, hkK⟩ := Finset.mem_Icc.mp hk'
      exact hdef c hca k hk2 hkK
    have hcard : ((Finset.Icc 2 K).card : ℝ) ≤ 2 * (Nsplit P c : ℝ) := by
      rw [Nat.card_Icc, ← hKr]
      have : K + 1 - 2 ≤ K := by omega
      exact_mod_cast this
    have hnn : 0 ≤ A * lam c * c ^ (-(4 / 3) : ℝ) := by
      have := Real.rpow_nonneg hc0.le (-(4 / 3) : ℝ); positivity
    calc |∑ k ∈ Finset.Icc 2 K, Dk k| ≤ ∑ k ∈ Finset.Icc 2 K, |Dk k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 2 K, A * lam c * c ^ (-(4 / 3) : ℝ) := Finset.sum_le_sum hpt
      _ = ((Finset.Icc 2 K).card : ℝ) * (A * lam c * c ^ (-(4 / 3) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hnn
  -- the tip and the curve
  obtain ⟨-, hI⟩ := htip c hct
  obtain ⟨hIIcur, hcur'⟩ := hcur c hcs ((K : ℝ) + 1 / 2) hb1 hbc
  set I := ∫ y in Ioc xiStar (chiShOf D.toOuterStripDatum P c 1), 2 * deriv (McOf D.toOuterStripDatum P c) y * tauHatOf D P c y with hIdef
  set Jt := ∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), tauHatOf D P c (chiShOf D.toOuterStripDatum P c a) with hJt
  set J := ∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), (a - 1 / 4) ^ (2 / 3 : ℝ) with hJ
  -- the Airy moment
  have hAiry := hCm K (by omega)
  have hsplit : ∫ a in (1 / 4 : ℝ)..((K : ℝ) + 1 / 2), (a - 1 / 4) ^ (2 / 3 : ℝ) =
      9 / 20 * (3 / 4 : ℝ) ^ (2 / 3 : ℝ) + J := by
    have hΦc : Continuous (fun a : ℝ => (a - 1 / 4) ^ (2 / 3 : ℝ)) :=
      (continuous_id.sub continuous_const).rpow_const (fun _ => Or.inr (by norm_num))
    rw [← int_phi_tip, hJ, intervalIntegral.integral_add_adjacent_intervals (hΦc.intervalIntegrable _ _)
      (hΦc.intervalIntegrable _ _)]
  rw [hsplit, Icc_one_eq K (by omega), Finset.sum_insert (by simp)] at hAiry
  set S2 := ∑ k ∈ Finset.Icc 2 K, |airyZero k| / kappaComb with hS2
  set MK := 2 * (|airyZero 1| / kappaComb + S2) - 2 * (9 / 20 * (3 / 4 : ℝ) ^ (2 / 3 : ℝ) + J) with hMK
  have hMKb : |MK| ≤ Cm * (K : ℝ) ^ (-(1 / 3) : ℝ) := by
    exact hAiry
  set D.toOuterStripDatum := ∑ k ∈ Finset.Icc 2 K, Dk k with hD.toOuterStripDatum
  -- the identity
  have hid : (tauHatOf D P c (chi1Of D P c d) + 2 * ∑ k ∈ Finset.Icc 2 K, tauHatOf D P c (chiTildeOf D P c k) - I - 2 * Jt) -
      (-(lam c * |airyZero 1| / kappaComb) + lam c * d / kappaComb) =
      lam c * MK - (I - 9 / 10 * lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ)) -
        2 * (Jt - lam c * J) + 2 * D.toOuterStripDatum := by
    rw [hchi1, hsites, hMK]
    field_simp
    ring
  rw [hid]
  -- bounds
  have e1 : |lam c * MK| ≤ |Cm| * M * k23 * c⁻¹ :=
    moment_err hlam0 hc0 hM1 (by linarith) hKc hMKb (lam_mul_cm13 hc0)
  have hKb : (K : ℝ) + 1 / 2 ≤ Nn2 * c := by
    have : P.ν0 * c ≤ max 1 P.ν0 * c := mul_le_mul_of_nonneg_right hNnν hc0.le
    have h2 : (1 : ℝ) / 2 ≤ max 1 P.ν0 * c := by
      have : (1 : ℝ) ≤ max 1 P.ν0 := le_max_left _ _
      nlinarith only [this, hc1']
    rw [hNn2, hKr]; nlinarith only [this, h2, hNr]
  have e2 : 2 * |Jt - lam c * J| ≤ 6 * Cs * Nn2 * k23 * c⁻¹ :=
    curve_err hlam0 hc0 hCs hNn2' hb1 hKb hcur' (lam_mul_cm13 hc0)
  have hc43 : c * c ^ (-(4 / 3) : ℝ) = c ^ (-(1 / 3) : ℝ) := by
    calc c * c ^ (-(4 / 3) : ℝ) = c ^ (1 : ℝ) * c ^ (-(4 / 3) : ℝ) := by rw [Real.rpow_one]
      _ = c ^ ((1 : ℝ) + (-(4 / 3))) := (Real.rpow_add hc0 _ _).symm
      _ = _ := by norm_num
  have e3 : 2 * |D.toOuterStripDatum| ≤ 4 * P.ν0 * A * k23 * c⁻¹ := by
    have h1 : 2 * |D.toOuterStripDatum| ≤ 2 * ((2 * (Nsplit P c : ℝ)) * (A * lam c * c ^ (-(4 / 3) : ℝ))) :=
      mul_le_mul_of_nonneg_left hDsum (by norm_num)
    have h2 : (Nsplit P c : ℝ) * (A * lam c * c ^ (-(4 / 3) : ℝ)) ≤
        P.ν0 * c * (A * lam c * c ^ (-(4 / 3) : ℝ)) :=
      mul_le_mul_of_nonneg_right hNr (by have := Real.rpow_nonneg hc0.le (-(4 / 3) : ℝ); positivity)
    have h3 : P.ν0 * c * (A * lam c * c ^ (-(4 / 3) : ℝ)) = P.ν0 * A * (lam c * c ^ (-(1 / 3) : ℝ)) := by
      rw [← hc43]; ring
    rw [lam_mul_cm13 hc0] at h3
    nlinarith only [h1, h2, h3]
  have h4 := add_le_add (add_le_add (add_le_add e1 hI) e2) e3
  have h5 : |lam c * MK - (I - 9 / 10 * lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ)) - 2 * (Jt - lam c * J) + 2 * D.toOuterStripDatum| ≤
      |lam c * MK| + |I - 9 / 10 * lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ)| + 2 * |Jt - lam c * J| + 2 * |D.toOuterStripDatum| := by
    have := abs_sub_sub_two_le (lam c * MK) (I - 9 / 10 * lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ)) (Jt - lam c * J)
    have h6 := abs_add_le (lam c * MK - (I - 9 / 10 * lam c * (3 / 4 : ℝ) ^ (2 / 3 : ℝ)) - 2 * (Jt - lam c * J)) (2 * D.toOuterStripDatum)
    have h7 : |2 * D.toOuterStripDatum| = 2 * |D.toOuterStripDatum| := by rw [abs_mul, abs_two]
    linarith only [this, h6, h7]
  calc _ ≤ _ := h5
    _ ≤ _ := h4
    _ = _ := by ring


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tilde_site_defectOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tilde_site_defectOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tip_linear_moment_extOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_linear_moment_extOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
