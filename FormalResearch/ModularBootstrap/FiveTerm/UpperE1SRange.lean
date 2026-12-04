module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Rho1
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1VChain

/-!
# FIVE-U package E1, the range of `S` and the radius of `χ̃` (Lemma C11 (1), taper derivative clauses)

`G_sharp`: `|λ s_Ai - τ̂(χ^sh_a)| ≤ C λ (a^{-4/3} + c^{-2/3} a^{-2/3})`.  `S_range`: for `1 ≤ a ≤ k_tip c/4` the level
`S(a)` lies in `(3λ/4, 9/20]` and is `≥ ε/100`.  `rtilde_lower`: `τ̂(y) ≥ ε/100` forces `y - ξ_* ≥ ε/K`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

/-- `|G| ≤ C λ (a^{-4/3} + c^{-2/3} a^{-2/3})`. -/
lemma G_sharpOf (D : OuterTipDatum) (P : CutoffParams) : ∃ C0 : ℝ, 0 < C0 ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a →
    |GfunOf D P c a| ≤ C0 * (lam c * (a ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ))) := by
  obtain ⟨Cs, hCs, c1s, hc1s, hs⟩ := sigmaHatOf_site_error D P
  refine ⟨50000 + Cs, by positivity, c1s, hc1s, fun c hc a ha => ?_⟩
  have hc0 : 0 < c := by linarith
  have ha0 : 0 < a := by linarith
  have hl : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  obtain ⟨-, hs2⟩ := hs c hc a ha
  obtain ⟨h1, -⟩ := airySite_close ha
  have e : GfunOf D P c a = lam c * (airySite a - sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c a)) := by
    unfold GfunOf RfunOf
    rw [tauHatOf_eq_lam_mul D P hc0]; ring
  have hd : |airySite a - sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c a)| ≤
      50000 * a ^ (-(4 / 3) : ℝ) + Cs * c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ) := by
    have : airySite a - sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c a) =
        (airySite a - airySitePhi a) - (sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c a) - airySitePhi a) := by ring
    rw [this]
    exact (abs_sub _ _).trans (add_le_add h1 hs2)
  have hc23 : c ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hc23' : 0 ≤ c ^ (-(2 / 3) : ℝ) := (Real.rpow_pos_of_pos hc0 _).le
  have hp1 : 0 ≤ a ^ (-(4 / 3) : ℝ) := (Real.rpow_pos_of_pos ha0 _).le
  have hp2 : 0 ≤ a ^ (-(2 / 3) : ℝ) := (Real.rpow_pos_of_pos ha0 _).le
  rw [e, abs_mul, abs_of_pos hl]
  have h5 : |airySite a - sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c a)| ≤
      (50000 + Cs) * (a ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ)) := by
    have h6 : 0 ≤ c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ) := mul_nonneg hc23' hp2
    nlinarith only [hd, h6, hp1, hCs]
  calc lam c * |airySite a - sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c a)|
      ≤ lam c * ((50000 + Cs) * (a ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ))) :=
        mul_le_mul_of_nonneg_left h5 hl.le
    _ = _ := by ring

lemma G_sharp (P : CutoffParams) : ∃ C0 : ℝ, 0 < C0 ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a →
    |Gfun P c a| ≤ C0 * (lam c * (a ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ))) := by
  obtain ⟨C0, hC0, c1, hc1, h⟩ := G_sharpOf virasoroOuterTipDatum P
  refine ⟨C0, hC0, max c1 1, hc1.trans (le_max_left _ _), fun c hc a ha => ?_⟩
  have hc0 : 0 < c := by have := (le_max_right c1 1).trans hc; linarith
  rw [← GfunOf_virasoro P hc0 (by linarith)]
  exact h c ((le_max_left _ _).trans hc) a ha

lemma rpow23_cube {a : ℝ} (ha : 0 < a) : (a ^ (2 / 3 : ℝ)) ^ 3 = a ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num

/-- `s_Ai(a) ≥ a^{2/3}/100` for `a ≥ 1`. -/
lemma airySite_ge_rpow {a : ℝ} (ha : 1 ≤ a) : a ^ (2 / 3 : ℝ) / 100 ≤ airySite a := by
  have ha0 : 0 < a := by linarith
  have hp0 : 0 < a ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos ha0 _
  have hp3 := rpow23_cube ha0
  have hg := airySite_gt ha
  by_cases h : a ≤ 500
  · have : a ^ (2 / 3 : ℝ) ≤ 64 := by
      by_contra hn
      replace hn := not_le.mp hn
      have h1 : (64 : ℝ) ^ 3 < (a ^ (2 / 3 : ℝ)) ^ 3 := pow_lt_pow_left₀ hn (by norm_num) (by norm_num)
      rw [hp3] at h1
      nlinarith only [h1, h, ha]
    linarith only [this, hg]
  · replace h := not_le.mp h
    obtain ⟨hAi, -⟩ := airySite_close ha
    have hΦ := airySitePhi_ge_half ha
    have hq : a ^ (-(4 / 3) : ℝ) * a ^ (4 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add ha0]; norm_num
    have hq2 : a ^ (2 / 3 : ℝ) * a ^ (4 / 3 : ℝ) = a ^ 2 := by
      rw [← Real.rpow_add ha0]
      have : (2 / 3 + 4 / 3 : ℝ) = (2 : ℕ) := by norm_num
      rw [this, Real.rpow_natCast]
    have hp4 : 0 < a ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos ha0 _
    have hp5 : 0 ≤ a ^ (-(4 / 3) : ℝ) := (Real.rpow_pos_of_pos ha0 _).le
    have h200 : 200000 ≤ a ^ 2 := by nlinarith only [h]
    have : 50000 * a ^ (-(4 / 3) : ℝ) ≤ a ^ (2 / 3 : ℝ) / 4 := by
      have h1 : 4 * 50000 * a ^ (-(4 / 3) : ℝ) * a ^ (4 / 3 : ℝ) ≤ a ^ (2 / 3 : ℝ) * a ^ (4 / 3 : ℝ) := by
        rw [hq2]
        have : 4 * 50000 * a ^ (-(4 / 3) : ℝ) * a ^ (4 / 3 : ℝ) = 200000 := by
          have e : 4 * 50000 * a ^ (-(4 / 3) : ℝ) * a ^ (4 / 3 : ℝ) =
              200000 * (a ^ (-(4 / 3) : ℝ) * a ^ (4 / 3 : ℝ)) := by ring
          rw [e, hq]; ring
        linarith only [this, h200]
      have h2 := le_of_mul_le_mul_right h1 hp4
      linarith only [h2]
    have h3 : airySitePhi a - airySite a ≤ 50000 * a ^ (-(4 / 3) : ℝ) := by
      have := (abs_le.mp hAi).1
      linarith only [this]
    linarith only [h3, this, hΦ, hp0]

/-- **The range of `S`**: for `c` large and `1 ≤ a ≤ k_tip c/4`, `3λ/4 < S(a) ≤ 9/20` and `S(a) ≥ ε/100`; also the same
for `R(a) = τ̂(χ^sh_a)`. -/
theorem S_rangeOf (D : OuterTipDatum) (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a → a ≤ kTip / 4 * c →
    3 / 4 * lam c < SfunOf D P c a ∧ SfunOf D P c a ≤ 9 / 20 ∧ epsA c a / 100 ≤ SfunOf D P c a ∧
      3 / 4 * lam c ≤ RfunOf D P c a ∧ RfunOf D P c a ≤ 9 / 20 := by
  obtain ⟨Cs, hCs, c1s, hc1s, hs⟩ := sigmaHatOf_site_error D P
  have hk := kTip_pos
  set M : ℝ := max 50000 Cs with hM
  have hM0 : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨cs, hcs, hsm⟩ := lam_le_of_large (show 0 < 1 / (20 * M) by positivity)
  refine ⟨max c1s cs, le_trans hc1s (le_max_left _ _), fun c hc a ha hac => ?_⟩
  have hc_s : c1s ≤ c := (le_max_left _ _).trans hc
  have hc_sm : cs ≤ c := (le_max_right _ _).trans hc
  have hc1 : 1 ≤ c := hc1s.trans hc_s
  have hc0 : 0 < c := by linarith
  have ha0 : 0 < a := by linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  have hlamM : lam c * M ≤ 1 / 20 := by
    have := hsm c hc_sm
    rw [le_div_iff₀ (by positivity)] at this
    linarith only [this]
  have hA : 3 / 4 ≤ a - 1 / 4 := by linarith
  set Φ := airySitePhi a with hΦ
  have hΦ0 : 0 < Φ := by rw [hΦ]; unfold airySitePhi; apply Real.rpow_pos_of_pos; linarith
  have hΦ3 : Φ ^ 3 = (a - 1 / 4) ^ 2 := airySitePhi_cube (by linarith)
  have hΦ34 : 3 / 4 < Φ := by
    have : (3 / 4 : ℝ) ^ 3 < Φ ^ 3 := by rw [hΦ3]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 3 hΦ0.le this
  have hlamΦ : lam c * Φ ≤ 2 / 5 := by
    have h1 : (lam c * Φ) ^ 3 ≤ (2 / 5) ^ 3 := by
      rw [mul_pow, show lam c = lambdaComb c from rfl, lambdaComb_cube hc0, hΦ3, one_div_mul_eq_div,
        div_le_iff₀ (by positivity)]
      have h2 : a - 1 / 4 ≤ kTip * c / 4 := by linarith
      have h3 : (a - 1 / 4) ^ 2 ≤ (kTip * c / 4) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
      nlinarith [h3]
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).mp h1
  obtain ⟨hsl, hsu⟩ := hs c hc_s a ha
  have hr43 : a ^ (-(4 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
  have hr23 : a ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
  have hc23 : c ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hsA34 := airySite_gt ha
  obtain ⟨hAi, -⟩ := airySite_close ha
  set sA := airySite a with hsA
  set σ := sigmaHatOf D P c (chiShOf D.toOuterStripDatum P c a) with hσ
  have hŝ : RfunOf D P c a = lam c * σ := by
    rw [hσ]; unfold RfunOf; exact tauHatOf_eq_lam_mul D P hc0 _
  obtain ⟨hθ0, hθ1⟩ := thetaCut_mem (a / (Nsplit P c : ℝ))
  set θ := thetaCut (a / (Nsplit P c : ℝ)) with hθ
  have hS : SfunOf D P c a = (1 - θ) * RfunOf D P c a + θ * (lam c * sA) := by
    unfold SfunOf GfunOf thS; rw [← hθ]; ring
  have hΦσ : Φ ≤ σ := by linarith
  have hsA_le : sA ≤ Φ + M := by
    have : sA - Φ ≤ 50000 * a ^ (-(4 / 3) : ℝ) := (le_abs_self _).trans hAi
    have h50 : 50000 * a ^ (-(4 / 3) : ℝ) ≤ M := by
      calc 50000 * a ^ (-(4 / 3) : ℝ) ≤ 50000 * 1 := mul_le_mul_of_nonneg_left hr43 (by norm_num)
        _ ≤ M := by linarith [le_max_left (50000 : ℝ) Cs]
    linarith
  have hσ_le : σ ≤ Φ + M := by
    have h1 : σ - Φ ≤ Cs * c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ) := (le_abs_self _).trans hsu
    have hrp23 : 0 ≤ a ^ (-(2 / 3) : ℝ) := (Real.rpow_pos_of_pos ha0 _).le
    have h2 : Cs * c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ) ≤ Cs * 1 * 1 := by
      have := mul_le_mul_of_nonneg_left hc23 hCs.le
      have := mul_le_mul this hr23 hrp23 (by positivity)
      linarith
    have : Cs ≤ M := le_max_right _ _
    linarith
  have hR_lo : 3 / 4 * lam c < RfunOf D P c a := by
    rw [hŝ]
    have := mul_lt_mul_of_pos_left (hΦ34.trans_le hΦσ) hlam0
    linarith only [this]
  have hR_hi : RfunOf D P c a ≤ 9 / 20 := by
    rw [hŝ]
    have := mul_le_mul_of_nonneg_left hσ_le hlam0.le
    linarith only [this, hlamΦ, hlamM]
  have hA_lo : 3 / 4 * lam c < lam c * sA := by
    have := mul_lt_mul_of_pos_left hsA34 hlam0
    linarith only [this]
  have hA_hi : lam c * sA ≤ 9 / 20 := by
    have := mul_le_mul_of_nonneg_left hsA_le hlam0.le
    linarith only [this, hlamΦ, hlamM]
  refine ⟨?_, ?_, ?_, hR_lo.le, hR_hi⟩
  · rw [hS]
    nlinarith only [mul_nonneg hθ0 (sub_nonneg.mpr hA_lo.le), mul_nonneg (sub_nonneg.mpr hθ1) (sub_nonneg.mpr hR_lo.le),
      hR_lo, hA_lo, hθ0, hθ1]
  · rw [hS]
    nlinarith only [mul_nonneg hθ0 (sub_nonneg.mpr hA_hi), mul_nonneg (sub_nonneg.mpr hθ1) (sub_nonneg.mpr hR_hi),
      hR_hi, hA_hi, hθ0, hθ1]
  · have hΦh := airySitePhi_ge_half ha
    have hAr := airySite_ge_rpow ha
    have h1 : lam c * (a ^ (2 / 3 : ℝ) / 100) ≤ RfunOf D P c a := by
      rw [hŝ]
      have : a ^ (2 / 3 : ℝ) / 100 ≤ σ := by linarith only [hΦh, hΦσ, Real.rpow_pos_of_pos ha0 (2 / 3 : ℝ)]
      exact mul_le_mul_of_nonneg_left this hlam0.le
    have h2 : lam c * (a ^ (2 / 3 : ℝ) / 100) ≤ lam c * sA := mul_le_mul_of_nonneg_left hAr hlam0.le
    have e : epsA c a / 100 = lam c * (a ^ (2 / 3 : ℝ) / 100) := by unfold epsA; ring
    rw [e, hS]
    nlinarith only [mul_nonneg hθ0 (sub_nonneg.mpr h2), mul_nonneg (sub_nonneg.mpr hθ1) (sub_nonneg.mpr h1), hθ0, hθ1]

/-- **The range of `S`**, Virasoro instance of `S_rangeOf`. -/
theorem S_range (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a : ℝ, 1 ≤ a → a ≤ kTip / 4 * c →
    3 / 4 * lam c < Sfun P c a ∧ Sfun P c a ≤ 9 / 20 ∧ epsA c a / 100 ≤ Sfun P c a ∧
      3 / 4 * lam c ≤ Rfun P c a ∧ Rfun P c a ≤ 9 / 20 := by
  obtain ⟨c1, hc1, h⟩ := S_rangeOf virasoroOuterTipDatum P
  refine ⟨max c1 1, hc1.trans (le_max_left _ _), fun c hc a ha hac => ?_⟩
  have hc0 : 0 < c := by have := (le_max_right c1 1).trans hc; linarith
  rw [← SfunOf_virasoro P hc0 (by linarith), ← RfunOf_virasoro P hc0 (by linarith)]
  exact h c ((le_max_left _ _).trans hc) a ha hac

/-- **Radius lower bound**: if `τ̂(y) ≥ ε/100` for `ξ_* < y ≤ ξ_* + 1`, then `ε ≤ K (y - ξ_*)`. -/
theorem rtildeOf_lower (D : OuterTipDatum) (P : CutoffParams) : ∃ K : ℝ, 1 ≤ K ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a y : ℝ, 1 ≤ a →
    xiStar < y → y ≤ xiStar + 1 → epsA c a / 100 ≤ tauHatOf D P c y → epsA c a ≤ K * (y - xiStar) := by
  obtain ⟨CΨ, hCΨ, hΨ⟩ := psiOf_bound D.toOuterStripDatum
  have hC := c1K0_pos
  obtain ⟨cL, hcL, hL⟩ := lam_mul_large (200 * CΨ)
  have hKd := P.Kδ_pos
  refine ⟨200 * (1 + c1K0), by nlinarith, max cL ((16 * P.Kδ) ^ 2 + 1), le_trans hcL (le_max_left _ _),
    fun c hc a y ha hy1 hy2 hS => ?_⟩
  have hcL' : cL ≤ c := (le_max_left _ _).trans hc
  have hcK : (16 * P.Kδ) ^ 2 + 1 ≤ c := (le_max_right _ _).trans hc
  have hc1 : 1 ≤ c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_nonneg P hc1
  have hδ1 := delta_lt_quarter P hcK
  have h1 := tauHatOf_sub_tau_le D P hc0 hΨ hδ0 (by linarith) hy1
  have h2 := langerTau_le_lin hy1.le (by linarith)
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  have hp1 : 1 ≤ a ^ (2 / 3 : ℝ) := Real.one_le_rpow ha (by norm_num)
  have hε : lam c ≤ epsA c a := by
    unfold epsA; nlinarith only [hp1, hlam0]
  have h3 : CΨ / c ≤ epsA c a / 200 := by
    rw [div_le_iff₀ hc0]
    have := hL c hcL'
    have h4 : 200 * CΨ ≤ c * epsA c a := this.trans (mul_le_mul_of_nonneg_left hε hc0.le)
    linarith only [h4]
  have h5 : tauHatOf D P c y ≤ (1 + c1K0) * (y - xiStar) + epsA c a / 200 := by
    have := (abs_le.mp h1).2
    linarith only [this, h2, h3]
  have h6 : epsA c a / 200 ≤ (1 + c1K0) * (y - xiStar) := by linarith only [h5, hS]
  nlinarith only [h6]

/-- **Radius lower bound**, Virasoro instance of `rtildeOf_lower`. -/
theorem rtilde_lower (P : CutoffParams) : ∃ K : ℝ, 1 ≤ K ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ a y : ℝ, 1 ≤ a →
    xiStar < y → y ≤ xiStar + 1 → epsA c a / 100 ≤ tauHat P c y → epsA c a ≤ K * (y - xiStar) := by
  obtain ⟨K, hK, c1, hc1, h⟩ := rtildeOf_lower virasoroOuterTipDatum P
  refine ⟨K, hK, c1, hc1, fun c hc a y ha hy1 hy2 hS => ?_⟩
  rw [← tauHatOf_virasoro P c hy1.le] at hS
  exact h c hc a y ha hy1 hy2 hS

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.S_rangeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms S_rangeOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.rtildeOf_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rtildeOf_lower

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.G_sharpOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms G_sharpOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.S_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms S_range

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.rtilde_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rtilde_lower

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.G_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms G_sharp

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
