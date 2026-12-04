module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6HoleB
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6ThetaSize
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Low

/-!
# FIVE-U package E6, step S8 (N4): exponentiation of the log assembly

`exp_assembly`: if `|L - (-(3/2) f(ξ_*) + ε_tip + holeEuler P c x n)| ≤ ε ≤ 1` (the conclusion of `log_assembly` with
`ε = K log c/c + 2|θ_n| + C_θ thetaCost`), then `e^L > 0` and
`|e^L / (2 T_{ξ_*}(x)^{-3/2} (1 + ε_tip)) - (1 + coshm1II(x) - cos(2π(ã - ⌊ã⌋)))| ≤ K (log c/c + ε)`
for `x = χ̃(ã) ≥ x_split`, `|ã - n| ≤ 1/2`, `n ≥ N_split`.  Inputs: `hole_bracket` (the bracket
`cosh(2π√W) - cos 2πς` is the comparison bracket up to `O(1/c)`), `TXi_pos_exp`, `exp_div_one_add_le`
(`e^{ε_tip}/(1 + ε_tip) = 1 + O(ε_tip²)`, `ε_tip ≤ Q λ`).  Class: proved.
-/

@[expose] public section

open Set Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap.Upper.Comb UpperDesign UpperE1 OuterStrip FormalResearch.Special

lemma lam_sq_le_inv {c : ℝ} (hc : 1 / kTip ≤ c) (hc0 : 0 < c) : lam c ^ 2 ≤ (kTip * c)⁻¹ := by
  have hk := kTip_pos
  have h1 : 1 ≤ kTip * c := by rw [div_le_iff₀ hk] at hc; linarith
  have : lam c ^ 2 = (kTip * c) ^ (-(4 / 3) : ℝ) := by
    unfold lam lambdaComb
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [this]
  exact rpow_le_inv_of_le h1 (by norm_num)

set_option maxHeartbeats 1000000 in
theorem exp_assemblyOf (D : OuterTipDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xsplitOf D P.toCutoffParams c ≤ x → ∀ (a : ℝ) (n : ℕ),
      (Nsplit P.toCutoffParams c : ℝ) ≤ n → chiTildeOf D P.toCutoffParams c a = x → |a - n| ≤ 1 / 2 →
      ∀ L ε : ℝ, 0 ≤ ε → ε ≤ 1 →
        |L - (-(3 / 2) * realLogT x xiStar + epsTip c x + holeEulerOf D P c x n)| ≤ ε →
        0 < Real.exp L ∧
        |Real.exp L / (2 * TXi x ^ (-(3 / 2) : ℝ) * (1 + epsTip c x)) -
            (1 + coshm1II P c x - Real.cos (2 * π * (a - ⌊a⌋)))| ≤ K * (Real.log c / c + ε) := by
  obtain ⟨K1, hK1, hbr'⟩ := hole_bracketOf D P0 hν
  obtain ⟨rx, hrx, c1x, hc1x, hxs⟩ := xsplit_geOf D P0 hν
  obtain ⟨Q, hQ0, hQ⟩ := epsTip_le_lam hrx
  obtain ⟨cl, hcl1, hcl⟩ := lam_le_of_large (show 0 < 1 / (2 * Q) by positivity)
  obtain ⟨A, c1z, hA, hc1z, hsize⟩ := s1_size_lowOf D P0 hν
  obtain ⟨cA, hAc⟩ := Acoef_le_one
  have hk := kTip_pos
  refine ⟨30 * (Q ^ 2 / kTip) + K1 + 10, by positivity, fun P hP => ?_⟩
  subst hP
  obtain ⟨c1b, hc1b, hbr⟩ := hbr' P rfl
  obtain ⟨c1p, hc1p, hpos⟩ := cmbWOf_pos D P hν
  have hν0 : 0 < P.ν0 := P.toCutoffParams.ν0_pos
  have hKd := P.Kδ_pos
  have hCb1 := P.one_le_Cbuf
  obtain ⟨cb, hcb, hb⟩ := UpperE8.ell_le_eps (show 0 < 1 / (4 * P.Cbuf) by positivity)
  refine ⟨max (max (max c1b c1x) (max cl (max c1p c1z))) (max (max cb cA)
      (max (max ((16 * P.Kδ) ^ 2 + 1) (1 / kTip)) (max (K1 + 3) (4 / P.ν0)))),
    le_trans hc1b (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)), ?_⟩
  intro c hc x hx a n hnN hax han L ε hε0 hε1 hL
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcb1, hcx⟩, hcl', hcp, hcz⟩, ⟨hcb', hcA⟩, ⟨hcd, hck⟩, hcK, hcν⟩ := hc
  set P0 := P.toCutoffParams with hP0
  have hc0 : 0 < c := by linarith [hc1b]
  have hc1 : 1 < c := by linarith
  have hxi : xiStar < x := by have := hxs c hcx; linarith
  obtain ⟨hTp, hTe⟩ := TXi_pos_exp hxi
  set T : ℝ := Real.log c / c with hT
  have hlogc : 1 ≤ Real.log c := (Real.le_log_iff_exp_le hc0).mpr (by linarith [Real.exp_one_lt_d9, hcK])
  have h1c : 1 / c ≤ T := div_le_div_of_nonneg_right hlogc hc0.le
  have hT0 : 0 ≤ T := by positivity
  -- the tip correction
  set eps := epsTip c x with heps
  have he0 : 0 ≤ eps := epsTip_nonneg hxi hc0
  have hρx : xiStar + rx ≤ x := le_trans (hxs c hcx) hx
  have heQ : eps ≤ Q * lam c := hQ c hc0 x hρx
  have hlam := hcl c hcl'
  have he_half : eps ≤ 1 / 2 := by
    refine heQ.trans ?_
    calc Q * lam c ≤ Q * (1 / (2 * Q)) := mul_le_mul_of_nonneg_left hlam hQ0.le
      _ = 1 / 2 := by field_simp
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  have hsq : eps ^ 2 ≤ Q ^ 2 / kTip * T := by
    have h1 : eps ^ 2 ≤ (Q * lam c) ^ 2 := pow_le_pow_left₀ he0 heQ 2
    have h2 := lam_sq_le_inv hck hc0
    calc eps ^ 2 ≤ (Q * lam c) ^ 2 := h1
      _ = Q ^ 2 * lam c ^ 2 := by ring
      _ ≤ Q ^ 2 * (kTip * c)⁻¹ := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Q ^ 2 / kTip * (1 / c) := by field_simp
      _ ≤ Q ^ 2 / kTip * T := mul_le_mul_of_nonneg_left h1c (by positivity)
  have hA12 := exp_div_one_add_le he0 he_half
  -- the hole bracket
  have hbra := hbr c hcb1 x hx a n hnN hax han
  -- positivity of the hole bracket
  have h2c : 2 / P.ν0 ≤ c := by
    have : 2 / P.ν0 ≤ 4 / P.ν0 := div_le_div_of_nonneg_right (by norm_num) hν0.le
    linarith
  have hNge := nsplit_ge P0 h2c
  have hnn : P.ν0 * c / 4 ≤ (n : ℝ) := by
    have := le_trans hNge.2 hnN
    have : 0 ≤ P.ν0 * c := by positivity
    linarith
  have hW := hpos c hcp (n : ℝ) hnn
  obtain ⟨hxj0, hxj1, -, -, -⟩ := hsize c hcz (n : ℝ) hnn
  set s1n := deriv (chiTildeOf D P0 c) (n : ℝ) with hs1n
  have hs1pos : 0 < s1n := by linarith
  have hsq0 : 0 < Real.sqrt (cmbWOf D P c n / s1n ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hch1 : 1 < Real.cosh (2 * π * Real.sqrt (cmbWOf D P c n / s1n ^ 2)) :=
    Real.one_lt_cosh.2 (by positivity)
  set Ba := Real.cosh (2 * π * Real.sqrt (cmbWOf D P c n / s1n ^ 2)) -
    Real.cos (2 * π * ((chiTildeOf D P0 c n - x) / s1n)) with hBa
  have hBa0 : 0 < Ba := by
    have := Real.cos_le_one (2 * π * ((chiTildeOf D P0 c n - x) / s1n)); rw [hBa]; linarith
  have hEul : Real.exp (holeEulerOf D P c x n) = 2 * Ba := by
    unfold holeEulerOf
    rw [Real.exp_add, Real.exp_log two_pos, Real.exp_log hBa0]
  set Lc := -(3 / 2) * realLogT x xiStar + eps + holeEulerOf D P c x n with hLc
  have hLc' : Real.exp Lc = TXi x ^ (-(3 / 2) : ℝ) * Real.exp eps * (2 * Ba) := by
    rw [hLc, Real.exp_add, Real.exp_add, hTe, hEul]
  have hLeq : Real.exp L = Real.exp Lc * Real.exp (L - Lc) := by rw [← Real.exp_add]; congr 1; ring
  have hTpow : 0 < TXi x ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos hTp _
  set E := Real.exp (L - Lc) with hE
  have hEpos : 0 < E := Real.exp_pos _
  have hL1 : |L - Lc| ≤ 1 := hL.trans hε1
  have hE1 : |E - 1| ≤ 2 * ε := (Real.abs_exp_sub_one_le hL1).trans (by linarith)
  have hE3 : E ≤ 3 := by have := (abs_le.1 hE1).2; linarith
  have hR : Real.exp L / (2 * TXi x ^ (-(3 / 2) : ℝ) * (1 + eps)) =
      Real.exp eps / (1 + eps) * Ba * E := by
    rw [hLeq, hLc']
    have : 0 < 1 + eps := by linarith
    field_simp
  refine ⟨Real.exp_pos _, ?_⟩
  rw [hR]
  -- the comparison bracket
  have hδ0 := delta_pos P0 hc1
  have hδ1 := (delta_lt_quarter P0 hcd).le
  have hCb : P.Cbuf * (c ^ (-1 : ℝ) * Real.log c) ≤ 1 / 4 := by
    have := hb c hcb'
    calc P.Cbuf * (c ^ (-1 : ℝ) * Real.log c) ≤ P.Cbuf * (1 / (4 * P.Cbuf)) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = 1 / 4 := by field_simp
  have hY2 := UpperE8.coshm1II_le_two P hc1 hxi hδ0 hδ1 hCb
  have hY0 := (coshm1II_facts P hc1 hxi hδ0 hδ1).1
  set Bt := 1 + coshm1II P c x - Real.cos (2 * π * (a - ⌊a⌋)) with hBt
  have hBt4 : Bt ≤ 4 := by
    have := Real.neg_one_le_cos (2 * π * (a - ⌊a⌋)); rw [hBt]; linarith
  have hK1c : K1 / c ≤ 1 := by rw [div_le_iff₀ hc0]; linarith
  have hBaBt : |Ba - Bt| ≤ K1 / c := hbra
  have hBa5 : Ba ≤ 5 := by have := (abs_le.1 hBaBt).2; linarith
  have hA1 := hA12.1
  have hA1' := hA12.2
  set A1 := Real.exp eps / (1 + eps) with hA1def
  have hAE : |A1 * E - 1| ≤ 6 * eps ^ 2 + 2 * ε := by
    have e1 : A1 * E - 1 = (A1 - 1) * E + (E - 1) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ A1 - 1), abs_of_pos hEpos]
    have : (A1 - 1) * E ≤ 2 * eps ^ 2 * 3 :=
      mul_le_mul (by linarith) hE3 hEpos.le (by positivity)
    linarith [hE1]
  have hmain : |A1 * Ba * E - Ba| ≤ 5 * (6 * eps ^ 2 + 2 * ε) := by
    have : A1 * Ba * E - Ba = Ba * (A1 * E - 1) := by ring
    rw [this, abs_mul, abs_of_pos hBa0]
    exact mul_le_mul hBa5 hAE (abs_nonneg _) (by norm_num)
  have hKc : K1 / c ≤ K1 * T := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h1c hK1
  have e1 := abs_le.1 hmain
  have e2 := abs_le.1 hBaBt
  have hq0 : 0 ≤ Q ^ 2 / kTip := div_nonneg (sq_nonneg _) hk.le
  refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith only [e1.1, e1.2, e2.1, e2.2, hKc, hsq, hq0, hT0, hε0, hK1]

theorem exp_assembly (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xsplit P.toCutoffParams c ≤ x → ∀ (a : ℝ) (n : ℕ),
      (Nsplit P.toCutoffParams c : ℝ) ≤ n → chiTilde P.toCutoffParams c a = x → |a - n| ≤ 1 / 2 →
      ∀ L ε : ℝ, 0 ≤ ε → ε ≤ 1 →
        |L - (-(3 / 2) * realLogT x xiStar + epsTip c x + holeEuler P c x n)| ≤ ε →
        0 < Real.exp L ∧
        |Real.exp L / (2 * TXi x ^ (-(3 / 2) : ℝ) * (1 + epsTip c x)) -
            (1 + coshm1II P c x - Real.cos (2 * π * (a - ⌊a⌋)))| ≤ K * (Real.log c / c + ε) := by
  obtain ⟨K, hK, h⟩ := exp_assemblyOf virasoroOuterTipDatum P0 hν
  refine ⟨K, hK, fun P hP => ?_⟩
  obtain ⟨c1, hc1, hc⟩ := h P hP
  refine ⟨c1, hc1, fun c hcc x hx a n hnN hax han L ε hε0 hε1 hL => ?_⟩
  have hc0 : 0 < c := by linarith
  have hfun := chiTildeOf_virasoro_fun P.toCutoffParams hc0
  have hx' : xsplitOf virasoroOuterTipDatum P.toCutoffParams c ≤ x := by rwa [xsplitOf_virasoro_pos P.toCutoffParams hc0]
  have hL' : |L - (-(3 / 2) * realLogT x xiStar + epsTip c x + holeEulerOf virasoroOuterTipDatum P c x n)| ≤ ε := by
    rwa [holeEulerOf_virasoro P hc0]
  exact hc c hcc x hx' a n hnN (by simpa only [hfun] using hax) han L ε hε0 hε1 hL'

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.exp_assembly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exp_assembly

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
