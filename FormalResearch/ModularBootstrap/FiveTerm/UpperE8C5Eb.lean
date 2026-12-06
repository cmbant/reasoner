module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Amp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Eps
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Tau

/-!
# FIVE-U package E8, part 55: size of `χ̃_a - ξ_*` from below, and the bounded exponent of `Υ` (step C5.2d)

`chiTilde_eps_lower`: `λ a^{2/3} ≤ K (χ̃_a - ξ_*)` for `1 ≤ a ≤ k_tip c/4` (`a ≤ 2N`: `tilde_derivs`, `S_range`, `rtilde_lower`; `a > 2N`: `χ̃ = χ^sh`,
`chiSh_sizes`).  Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign UpperE1 UpperE6 FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped

/-- **Lower size of the taper**: `ε(a) = λ a^{2/3} ≤ K (χ̃_a - ξ_*)`. -/
theorem chiTildeOf_eps_lower (D : OuterStrip.OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ K c1 : ℝ, 1 ≤ K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, 1 ≤ a → a ≤ kTip / 4 * c → epsA c a ≤ K * (chiTildeOf D P c a - xiStar) := by
  obtain ⟨B, Kw, hB, hKw, c1T, hc1T, hT⟩ := tilde_derivsOf D P hν
  obtain ⟨c1R, hc1R, hR⟩ := S_rangeOf D P
  obtain ⟨Kr, hKr, c1r, hc1r, hrl⟩ := rtildeOf_lower D P
  obtain ⟨K, hK, c1x, hc1x, hsz⟩ := chiShOf_sizes D.toOuterStripDatum P
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  refine ⟨max Kr K, max (max (max c1T c1R) (max c1r c1x)) (2 / P.ν0), le_trans hKr (le_max_left _ _),
    le_trans hc1T (le_trans (le_max_left _ _) ((le_max_left _ _).trans (le_max_left _ _))), fun c hc a ha hac => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcT, hcR⟩, hcr, hcx⟩, hcN⟩ := hc
  have hc0 : 0 < c := by linarith [hc1T]
  have hNge := nsplit_ge P hcN
  have hNle : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  set N : ℝ := (Nsplit P c : ℝ) with hN
  have h2N : 2 * N ≤ kTip / 5 * c := by nlinarith only [hNle, hν, hc0]
  have hep : 0 ≤ epsA c a := by
    unfold epsA
    have : 0 ≤ lam c := by unfold lam lambdaComb; positivity
    positivity
  by_cases h : a ≤ 2 * N
  · obtain ⟨t1, t2, t3, -, -, hav⟩ := hT c hcT
    obtain ⟨-, hhi, hτ, -⟩ := hav a ha h
    have hxi : xiStar < chiTildeOf D P c a := by
      obtain ⟨hlo, -⟩ := hav a ha h
      have : 0 < Kw / c := by positivity
      linarith
    have hS := (hR c hcR a ha (by nlinarith only [h, h2N, hk, hc0])).2.2.1
    have hε : epsA c a ≤ Kr * (chiTildeOf D P c a - xiStar) := by
      refine hrl c hcr a _ ha hxi hhi ?_
      rw [hτ]; exact hS
    exact hε.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  · have h2 := not_le.mp h
    have hca : chiTildeOf D P c a = chiShOf D.toOuterStripDatum P c a := by
      unfold chiTildeOf; rw [ite_eq_right (not_le.mpr h2)]
    obtain ⟨hlt, hlow, -⟩ := hsz c hcx a ha hac
    rw [hca]
    have : epsA c a ≤ K * (chiShOf D.toOuterStripDatum P c a - xiStar) := by
      have := mul_le_mul_of_nonneg_left hlow (by linarith : 0 ≤ K)
      rwa [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))

/-- **Lower size of the taper**: `ε(a) = λ a^{2/3} ≤ K (χ̃_a - ξ_*)`. -/
theorem chiTilde_eps_lower (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ K c1 : ℝ, 1 ≤ K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, 1 ≤ a → a ≤ kTip / 4 * c → epsA c a ≤ K * (chiTilde P c a - xiStar) := by
  obtain ⟨B, Kw, hB, hKw, c1T, hc1T, hT⟩ := tilde_derivs P hν
  obtain ⟨c1R, hc1R, hR⟩ := S_range P
  obtain ⟨Kr, hKr, c1r, hc1r, hrl⟩ := rtilde_lower P
  obtain ⟨K, hK, c1x, hc1x, hsz⟩ := chiSh_sizes P
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  refine ⟨max Kr K, max (max (max c1T c1R) (max c1r c1x)) (2 / P.ν0), le_trans hKr (le_max_left _ _),
    le_trans hc1T (le_trans (le_max_left _ _) ((le_max_left _ _).trans (le_max_left _ _))), fun c hc a ha hac => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcT, hcR⟩, hcr, hcx⟩, hcN⟩ := hc
  have hc0 : 0 < c := by linarith [hc1T]
  have hNge := nsplit_ge P hcN
  have hNle : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  set N : ℝ := (Nsplit P c : ℝ) with hN
  have h2N : 2 * N ≤ kTip / 5 * c := by nlinarith only [hNle, hν, hc0]
  have hep : 0 ≤ epsA c a := by
    unfold epsA
    have : 0 ≤ lam c := by unfold lam lambdaComb; positivity
    positivity
  by_cases h : a ≤ 2 * N
  · obtain ⟨t1, t2, t3, -, -, hav⟩ := hT c hcT
    obtain ⟨-, hhi, hτ, -⟩ := hav a ha h
    have hxi : xiStar < chiTilde P c a := by
      obtain ⟨hlo, -⟩ := hav a ha h
      have : 0 < Kw / c := by positivity
      linarith
    have hS := (hR c hcR a ha (by nlinarith only [h, h2N, hk, hc0])).2.2.1
    have hε : epsA c a ≤ Kr * (chiTilde P c a - xiStar) := by
      refine hrl c hcr a _ ha hxi hhi ?_
      rw [hτ]; exact hS
    exact hε.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  · have h2 := not_le.mp h
    have hca : chiTilde P c a = chiSh P c a := by
      unfold chiTilde; rw [ite_eq_right (not_le.mpr h2)]
    obtain ⟨hlt, hlow, -⟩ := hsz c hcx a ha hac
    rw [hca]
    have : epsA c a ≤ K * (chiSh P c a - xiStar) := by
      have := mul_le_mul_of_nonneg_left hlow (by linarith : 0 ≤ K)
      rwa [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))

lemma Acoef_eq_mul_lam {c : ℝ} (hc : 0 < c) : Acoef c = (|airyZero 1| / betaTip * (π / (2 * √2)) * kTip ^ (2 / 3 : ℝ)) * lam c := by
  have hk := kTip_pos
  have hl : lam c = kTip ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ) := by
    unfold lam lambdaComb; rw [Real.mul_rpow hk.le hc.le]
  have hkp : 0 < kTip ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hk _
  have hcp : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc _
  rw [hl, Real.rpow_neg hk.le, Real.rpow_neg hc.le]
  unfold Acoef
  have := betaTip_pos
  field_simp

/-- `ε_tip(x) ≤ K_A λ/(x - ξ_*)` on the tip window `x - ξ_* ≤ 1`. -/
theorem epsTip_le : ∃ KA : ℝ, 0 < KA ∧ ∀ c : ℝ, 0 < c → ∀ x : ℝ, xiStar < x → x - xiStar ≤ 1 →
    epsTip c x ≤ KA * lam c / (x - xiStar) := by
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have ha1 : 0 < |airyZero 1| := abs_pos.2 (airyZero_neg 1).ne
  have hb := betaTip_pos
  have hpi := Real.pi_pos
  have hk := kTip_pos
  set Cc : ℝ := Real.cosh (π * (xiStar + 1)) + √2 with hCc
  have hCc0 : 0 < Cc := by have := Real.cosh_pos (π * (xiStar + 1)); positivity
  set KA0 : ℝ := |airyZero 1| / betaTip * (π / (2 * √2)) * kTip ^ (2 / 3 : ℝ) with hKA0
  have hKA : 0 < KA0 := mul_pos (mul_pos (div_pos ha1 hb) (div_pos hpi (by positivity))) (Real.rpow_pos_of_pos hk _)
  refine ⟨KA0 * Cc / π, div_pos (mul_pos hKA hCc0) hpi, fun c hc x hx hx1 => ?_⟩
  have hρ : 0 < x - xiStar := sub_pos.2 hx
  have h1 := epsTip_eq (c := c) hx
  unfold Psi at h1
  have hA := Acoef_eq_mul_lam hc
  have hAp := Acoef_pos hc
  have hlam : 0 < lam c := by unfold lam lambdaComb; positivity
  set v := vx x with hv
  have hvN : v = (Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2) := rfl
  have hcos : Real.cosh (π * x) ≤ Real.cosh (π * (xiStar + 1)) := by
    apply Real.cosh_le_cosh.2
    have hxp := xiStar_pos
    rw [abs_of_pos (by nlinarith only [hxp, hpi, hx]), abs_of_pos (by nlinarith only [hxp, hpi])]
    nlinarith only [hx1, hpi]
  have hN := cosh_sub_ge hx.le
  have hcp := Real.cosh_pos (π * x)
  have hvlow : π * (x - xiStar) / Cc ≤ v := by
    rw [hvN, div_le_div_iff₀ hCc0 (by positivity)]
    have : 0 ≤ π * (x - xiStar) := by positivity
    have hCc' : Real.cosh (π * x) + √2 ≤ Cc := by rw [hCc]; linarith only [hcos]
    nlinarith only [mul_le_mul_of_nonneg_right hN hCc0.le, mul_le_mul_of_nonneg_left hCc' this]
  have hvpos : 0 < v := lt_of_lt_of_le (by positivity) hvlow
  have hvle : v⁻¹ ≤ Cc / (π * (x - xiStar)) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hvpos (by positivity)]
    rw [div_le_iff₀ hCc0] at hvlow
    linarith only [hvlow]
  have hε : epsTip c x = Acoef c * (v⁻¹ - v) := by linarith only [h1]
  rw [hε, hA]
  calc KA0 * lam c * (v⁻¹ - v) ≤ KA0 * lam c * v⁻¹ := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ KA0 * lam c * (Cc / (π * (x - xiStar))) := by gcongr
    _ = KA0 * Cc / π * lam c / (x - xiStar) := by field_simp

/-- **The exponent of `Υ` is bounded over `D : OuterTipDatum`.** -/
theorem expo_boundOf (D : OuterStrip.OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) :
    ∃ M c1 : ℝ, 0 ≤ M ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, 1 ≤ a → a ≤ kTip / 4 * c → chiTildeOf D P c a - xiStar ≤ 1 →
      epsTip c (chiTildeOf D P c a) ≤ M ∧ |airyZero 1| * lam c / (kappaComb * langerTau (chiTildeOf D P c a)) ≤ M := by
  obtain ⟨K, c1, hK, hc1, hlow⟩ := chiTildeOf_eps_lower D P hν
  obtain ⟨KA, hKA, hε⟩ := epsTip_le
  obtain ⟨c1m, hc1m, hm⟩ := chiTildeOf_mono D P hν
  have hκ := kappaComb_pos
  have ha1 : 0 < |airyZero 1| := abs_pos.2 (airyZero_neg 1).ne
  refine ⟨KA * K + 5 * |airyZero 1| / (4 * kappaComb) * K, max c1 c1m, by positivity, le_trans hc1 (le_max_left _ _),
    fun c hc a ha hac hx1 => ?_⟩
  have hc0 : 0 < c := by linarith [hc1, (le_max_left c1 c1m).trans hc]
  have hxi := (hm c (le_trans (le_max_right _ _) hc)).2 a ha
  have hρ : 0 < chiTildeOf D P c a - xiStar := sub_pos.2 hxi
  have hlam : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  have hl := hlow c (le_trans (le_max_left _ _) hc) a ha hac
  have hl1 : lam c ≤ K * (chiTildeOf D P c a - xiStar) := by
    have : lam c ≤ epsA c a := by
      unfold epsA
      have : (1 : ℝ) ≤ a ^ (2 / 3 : ℝ) := Real.one_le_rpow ha (by norm_num)
      nlinarith only [this, hlam]
    linarith only [this, hl]
  have hr : lam c / (chiTildeOf D P c a - xiStar) ≤ K := by rw [div_le_iff₀ hρ]; exact hl1
  constructor
  · have := hε c hc0 _ hxi hx1
    calc epsTip c (chiTildeOf D P c a) ≤ KA * lam c / (chiTildeOf D P c a - xiStar) := this
      _ = KA * (lam c / (chiTildeOf D P c a - xiStar)) := by ring
      _ ≤ KA * K := by gcongr
      _ ≤ _ := by
          have : 0 ≤ 5 * |airyZero 1| / (4 * kappaComb) * K := by positivity
          linarith
  · have ht := langerTau_ge_lin hxi.le
    have htp : 0 < langerTau (chiTildeOf D P c a) := lt_of_lt_of_le (by positivity) ht
    calc |airyZero 1| * lam c / (kappaComb * langerTau (chiTildeOf D P c a))
        ≤ |airyZero 1| * lam c / (kappaComb * (4 / 5 * (chiTildeOf D P c a - xiStar))) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left ht hκ.le
      _ = 5 * |airyZero 1| / (4 * kappaComb) * (lam c / (chiTildeOf D P c a - xiStar)) := by field_simp
      _ ≤ 5 * |airyZero 1| / (4 * kappaComb) * K := by gcongr
      _ ≤ _ := by
          have : 0 ≤ KA * K := by positivity
          linarith

/-- **The exponent of `Υ` is bounded.**  For `1 ≤ a ≤ k_tip c/4` with `χ̃_a - ξ_* ≤ 1`: `ε_tip(χ̃_a)` and `|a_1| λ/(κ τ(χ̃_a))` are `≤ M`. -/
theorem expo_bound (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ M c1 : ℝ, 0 ≤ M ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, 1 ≤ a → a ≤ kTip / 4 * c → chiTilde P c a - xiStar ≤ 1 →
      epsTip c (chiTilde P c a) ≤ M ∧ |airyZero 1| * lam c / (kappaComb * langerTau (chiTilde P c a)) ≤ M := by
  obtain ⟨M, c1, hM, hc1, hc⟩ := expo_boundOf OuterStrip.virasoroOuterTipDatum P hν
  refine ⟨M, c1, hM, hc1, fun c hcc a ha hac hx1 => ?_⟩
  have hfun := UpperE6.chiTildeOf_virasoro_fun P (show 0 < c by linarith)
  simpa only [hfun] using hc c hcc a ha hac (by rw [hfun]; exact hx1)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.chiTilde_eps_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chiTilde_eps_lower

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.epsTip_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms epsTip_le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.expo_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms expo_bound

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
