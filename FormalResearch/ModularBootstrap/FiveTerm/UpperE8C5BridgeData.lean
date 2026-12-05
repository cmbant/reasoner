module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Width
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Lower

/-!
# FIVE-U package E8, part 86: size inputs for the global bridge

* `xj1_two_thirds`: `(χ^sh)' ≥ (2/3) χ̃'` on `[ν_0 c/4, 2 N_split]` (the companion of `xj1Of_le_two_mul`);
* `etaSharp_N_bounds`: there is `g > 0` (depending on `P_0` only) with `g ≤ η♯_N² ≤ 1` for `N = N_split`, `c` large.

Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign UpperE1 UpperE6 OuterStrip FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Comb

/-- `(χ^sh)' ≥ (2/3) χ̃'` on `[ν_0 c/4, 2N]` over `D : OuterTipDatum`. -/
lemma xj1Of_two_thirds (D : OuterStrip.OuterTipDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, P0.ν0 * c / 4 ≤ a → a ≤ 2 * (Nsplit P0 c : ℝ) →
      2 / 3 * deriv (chiTildeOf D P0 c) a ≤ xj1Of D.toOuterStripDatum P0 c a := by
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
  have h7 := (abs_le.mp (hr.trans h6)).2
  have h8 : deriv (chiTildeOf D P0 c) a / xj1Of D.toOuterStripDatum P0 c a ≤ 3 / 2 := by linarith only [h7]
  rw [div_le_iff₀ hxpos] at h8
  linarith only [h8]

/-- `(χ^sh)' ≥ (2/3) χ̃'` on `[ν_0 c/4, 2N]`. -/
lemma xj1_two_thirds (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, P0.ν0 * c / 4 ≤ a → a ≤ 2 * (Nsplit P0 c : ℝ) → 2 / 3 * deriv (chiTilde P0 c) a ≤ xj1 P0 c a := by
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
  have h7 := (abs_le.mp (hr.trans h6)).2
  have h8 : deriv (chiTilde P0 c) a / xj1 P0 c a ≤ 3 / 2 := by linarith only [h7]
  rw [div_le_iff₀ hxpos] at h8
  linarith only [h8]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.xj1_two_thirds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xj1_two_thirds

/-- `arcosh(1+y)² ≤ 25` for `y ≤ 2`. -/
lemma arcosh_sq_le_25 {y : ℝ} (hy : 0 < y) (hy2 : y ≤ 2) : Real.arcosh (1 + y) ^ 2 ≤ 25 := by
  set t := Real.arcosh (1 + y) with ht
  have ht0 : 0 ≤ t := (Real.arcosh_pos (by linarith)).le
  have hc : Real.cosh t = 1 + y := Real.cosh_arcosh (by linarith)
  have h1 : Real.exp t ≤ 2 * Real.cosh t := by
    rw [Real.cosh_eq]
    have := Real.exp_pos (-t)
    linarith only [this]
  have h2 := Real.add_one_le_exp t
  have : t ≤ 5 := by linarith only [h1, h2, hc, hy2]
  nlinarith only [this, ht0]

/-- `g ≤ η♯_N² ≤ 1` at `N = N_split` over `D : OuterTipDatum`, with `g` depending on `P_0` only. -/
theorem etaSharpOf_N_bounds (D : OuterStrip.OuterTipDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) :
    ∃ g : ℝ, 0 < g ∧ ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      g ≤ etaSharpOf D P c (Nsplit P0 c : ℝ) ^ 2 ∧ etaSharpOf D P c (Nsplit P0 c : ℝ) ^ 2 ≤ 1 := by
  obtain ⟨Kw, c1w, hKw, hc1w, hw⟩ := chiTildeOf_eps_lower D P0 hν
  have hν0 := P0.ν0_pos
  set e0 : ℝ := (P0.ν0 / (2 * kTip)) ^ (2 / 3 : ℝ) with he0
  have he00 : 0 < e0 := by have := kTip_pos; positivity
  set ρ0 : ℝ := e0 / Kw with hρ0
  have hKw0 : 0 < Kw := by linarith
  have hρ00 : 0 < ρ0 := by positivity
  obtain ⟨y1, hy1, hy1c⟩ := coshm1II_lower hρ00
  obtain ⟨KA, hKA, hepsT⟩ := epsTip_le
  obtain ⟨B, Kw', hB, hKw', c1t, hc1t, htd⟩ := tilde_derivsOf D P0 hν
  obtain ⟨cl, hcl, hlam⟩ := lam_le_of_large (show 0 < ρ0 / KA by positivity)
  refine ⟨2 * (y1 / (1 + y1)) / (4 * π ^ 2), by positivity, fun P hP => ?_⟩
  subst hP
  obtain ⟨cb, hcb, hb⟩ := ell_le_eps (show 0 < 1 / (4 * P.Cbuf) by have := P.one_le_Cbuf; positivity)
  have hKp := P.Kδ_pos
  refine ⟨max (max (max c1w c1t) (max cb (2 / P.ν0))) (max cl ((8 * P.Kδ) ^ 2 + 1)), le_trans hc1w
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))), fun c hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcw, hct⟩, hcb', hcN⟩, hccl, hc8⟩ := hc
  have hc1 : 1 < c := lt_of_lt_of_le (lt_add_of_pos_left 1 (by positivity)) hc8
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P.toCutoffParams hc1
  have hδ4 := delta_le_quarter P.toCutoffParams hc8
  have hNge := nsplit_ge P.toCutoffParams hcN
  have hN1 : (1 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := hNge.1
  have hNk : (Nsplit P.toCutoffParams c : ℝ) ≤ kTip / 4 * c := by
    have : (Nsplit P.toCutoffParams c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
    nlinarith only [this, hν, hc0]
  have hρN : ρ0 ≤ chiTildeOf D P.toCutoffParams c (Nsplit P.toCutoffParams c) - xiStar := by
    rw [hρ0, div_le_iff₀ (by linarith : 0 < Kw)]
    have h1 := hw c hcw _ hN1 hNk
    have h2 := lam_mul_pow_ge P.toCutoffParams hcN
    unfold epsA at h1
    nlinarith only [h1, h2, he0]
  have hℓ : P.Cbuf * (c ^ (-1 : ℝ) * Real.log c) ≤ 1 / 4 := by
    have h := hb c hcb'
    rw [le_div_iff₀ (by have := P.one_le_Cbuf; positivity)] at h
    linarith only [h]
  have hx : xiStar < chiTildeOf D P.toCutoffParams c (Nsplit P.toCutoffParams c) := by linarith only [hρN, hρ00]
  have hYp := (coshm1II_facts P hc1 hx hδ0 hδ4).1
  obtain ⟨t1, t2, t3, -, -, hav⟩ := htd c hct
  have hxle : chiTildeOf D P.toCutoffParams c (Nsplit P.toCutoffParams c) ≤ xiStar + 1 :=
    (hav _ hN1 (by linarith)).2.1
  have heps : epsTip c (chiTildeOf D P.toCutoffParams c (Nsplit P.toCutoffParams c)) ≤ 1 := by
    have h1 := hepsT c hc0 _ hx (by linarith)
    refine h1.trans ?_
    have h2 := hlam c hccl
    have h3 : KA * lam c / (chiTildeOf D P.toCutoffParams c (Nsplit P.toCutoffParams c) - xiStar) ≤ 1 := by
      rw [div_le_one (by linarith)]
      have e : KA * (ρ0 / KA) = ρ0 := by field_simp
      have := mul_le_mul_of_nonneg_left h2 hKA.le
      linarith only [this, e, hρN]
    exact h3
  have hYl := hy1c P c _ hc1 hδ0 hδ4 (by linarith only [hρN]) heps
  have hY2 := coshm1II_le_two P hc1 hx hδ0 hδ4 hℓ
  set Y := coshm1II P c (chiTildeOf D P.toCutoffParams c (Nsplit P.toCutoffParams c)) with hYdef
  have hes : etaSharpOf D P c (Nsplit P.toCutoffParams c : ℝ) ^ 2 = Real.arcosh (1 + Y) ^ 2 / (4 * π ^ 2) := by
    unfold etaSharpOf; rw [div_pow, mul_pow]; ring
  have hpi := Real.pi_gt_three
  refine ⟨?_, ?_⟩
  · rw [hes]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine le_trans ?_ (arcosh_sq_ge hYp)
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [hYl, hy1]
  · rw [hes, div_le_one (by positivity)]
    have := arcosh_sq_le_25 hYp hY2
    nlinarith only [this, hpi]

/-- `g ≤ η♯_k² ≤ 1` for `N_split ≤ k ≤ 2 N_split` over `D : OuterTipDatum`, with `g` depending on `P_0` only. -/
theorem etaSharpOf_high_bounds (D : OuterStrip.OuterTipDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) :
    ∃ g : ℝ, 0 < g ∧ ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      ∀ k : ℕ, Nsplit P0 c ≤ k → k ≤ 2 * Nsplit P0 c →
        g ≤ etaSharpOf D P c (k : ℝ) ^ 2 ∧ etaSharpOf D P c (k : ℝ) ^ 2 ≤ 1 := by
  obtain ⟨Kw, c1w, hKw, hc1w, hw⟩ := chiTildeOf_eps_lower D P0 hν
  have hν0 := P0.ν0_pos
  set e0 : ℝ := (P0.ν0 / (2 * kTip)) ^ (2 / 3 : ℝ) with he0
  have he00 : 0 < e0 := by have := kTip_pos; positivity
  set ρ0 : ℝ := e0 / Kw with hρ0
  have hKw0 : 0 < Kw := by linarith
  have hρ00 : 0 < ρ0 := by positivity
  obtain ⟨y1, hy1, hy1c⟩ := coshm1II_lower hρ00
  obtain ⟨KA, hKA, hepsT⟩ := epsTip_le
  obtain ⟨B, Kw', hB, hKw', c1t, hc1t, htd⟩ := tilde_derivsOf D P0 hν
  obtain ⟨cl, hcl, hlam⟩ := lam_le_of_large (show 0 < ρ0 / KA by positivity)
  refine ⟨2 * (y1 / (1 + y1)) / (4 * π ^ 2), by positivity, fun P hP => ?_⟩
  subst hP
  obtain ⟨cb, hcb, hb⟩ := ell_le_eps (show 0 < 1 / (4 * P.Cbuf) by have := P.one_le_Cbuf; positivity)
  have hKp := P.Kδ_pos
  refine ⟨max (max (max c1w c1t) (max cb (2 / P.ν0))) (max cl ((8 * P.Kδ) ^ 2 + 1)), le_trans hc1w
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))), fun c hc k hkN hk2N => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcw, hct⟩, hcb', hcN⟩, hccl, hc8⟩ := hc
  have hc1 : 1 < c := lt_of_lt_of_le (lt_add_of_pos_left 1 (by positivity)) hc8
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P.toCutoffParams hc1
  have hδ4 := delta_le_quarter P.toCutoffParams hc8
  have hNge := nsplit_ge P.toCutoffParams hcN
  have hkNr : (Nsplit P.toCutoffParams c : ℝ) ≤ k := by exact_mod_cast hkN
  have hk2Nr : (k : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hk2N
  have hN1 : (1 : ℝ) ≤ (k : ℝ) := le_trans hNge.1 hkNr
  have hNk : (k : ℝ) ≤ kTip / 4 * c := by
    have : (Nsplit P.toCutoffParams c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
    nlinarith only [this, hν, hc0, hk2Nr, kTip_pos]
  have hρN : ρ0 ≤ chiTildeOf D P.toCutoffParams c k - xiStar := by
    rw [hρ0, div_le_iff₀ (by linarith : 0 < Kw)]
    have h1 := hw c hcw _ hN1 hNk
    have h2 := lam_mul_pow_ge P.toCutoffParams hcN
    have h3 : (Nsplit P.toCutoffParams c : ℝ) ^ (2 / 3 : ℝ) ≤ (k : ℝ) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hkNr (by norm_num)
    have h4 : lam c * (Nsplit P.toCutoffParams c : ℝ) ^ (2 / 3 : ℝ) ≤ lam c * (k : ℝ) ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left h3 (by unfold lam lambdaComb; have := kTip_pos; positivity)
    unfold epsA at h1
    nlinarith only [h1, h2, h4, he0]
  have hℓ : P.Cbuf * (c ^ (-1 : ℝ) * Real.log c) ≤ 1 / 4 := by
    have h := hb c hcb'
    rw [le_div_iff₀ (by have := P.one_le_Cbuf; positivity)] at h
    linarith only [h]
  have hx : xiStar < chiTildeOf D P.toCutoffParams c k := by linarith only [hρN, hρ00]
  have hYp := (coshm1II_facts P hc1 hx hδ0 hδ4).1
  obtain ⟨t1, t2, t3, -, -, hav⟩ := htd c hct
  have hxle : chiTildeOf D P.toCutoffParams c k ≤ xiStar + 1 :=
    (hav _ hN1 (by linarith)).2.1
  have heps : epsTip c (chiTildeOf D P.toCutoffParams c k) ≤ 1 := by
    have h1 := hepsT c hc0 _ hx (by linarith)
    refine h1.trans ?_
    have h2 := hlam c hccl
    have h3 : KA * lam c / (chiTildeOf D P.toCutoffParams c k - xiStar) ≤ 1 := by
      rw [div_le_one (by linarith)]
      have e : KA * (ρ0 / KA) = ρ0 := by field_simp
      have := mul_le_mul_of_nonneg_left h2 hKA.le
      linarith only [this, e, hρN]
    exact h3
  have hYl := hy1c P c _ hc1 hδ0 hδ4 (by linarith only [hρN]) heps
  have hY2 := coshm1II_le_two P hc1 hx hδ0 hδ4 hℓ
  set Y := coshm1II P c (chiTildeOf D P.toCutoffParams c k) with hYdef
  have hes : etaSharpOf D P c (k : ℝ) ^ 2 = Real.arcosh (1 + Y) ^ 2 / (4 * π ^ 2) := by
    unfold etaSharpOf; rw [div_pow, mul_pow]; ring
  have hpi := Real.pi_gt_three
  refine ⟨?_, ?_⟩
  · rw [hes]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine le_trans ?_ (arcosh_sq_ge hYp)
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [hYl, hy1]
  · rw [hes, div_le_one (by positivity)]
    have := arcosh_sq_le_25 hYp hY2
    nlinarith only [this, hpi]

/-- `g ≤ η♯_N² ≤ 1` at `N = N_split`, with `g` depending on `P_0` only. -/
theorem etaSharp_N_bounds (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ g : ℝ, 0 < g ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      g ≤ etaSharp P c (Nsplit P0 c : ℝ) ^ 2 ∧ etaSharp P c (Nsplit P0 c : ℝ) ^ 2 ≤ 1 := by
  obtain ⟨Kw, c1w, hKw, hc1w, hw⟩ := chiTilde_eps_lower P0 hν
  have hν0 := P0.ν0_pos
  set e0 : ℝ := (P0.ν0 / (2 * kTip)) ^ (2 / 3 : ℝ) with he0
  have he00 : 0 < e0 := by have := kTip_pos; positivity
  set ρ0 : ℝ := e0 / Kw with hρ0
  have hKw0 : 0 < Kw := by linarith
  have hρ00 : 0 < ρ0 := by positivity
  obtain ⟨y1, hy1, hy1c⟩ := coshm1II_lower hρ00
  obtain ⟨KA, hKA, hepsT⟩ := epsTip_le
  obtain ⟨B, Kw', hB, hKw', c1t, hc1t, htd⟩ := tilde_derivs P0 hν
  obtain ⟨cl, hcl, hlam⟩ := lam_le_of_large (show 0 < ρ0 / KA by positivity)
  refine ⟨2 * (y1 / (1 + y1)) / (4 * π ^ 2), by positivity, fun P hP => ?_⟩
  subst hP
  obtain ⟨cb, hcb, hb⟩ := ell_le_eps (show 0 < 1 / (4 * P.Cbuf) by have := P.one_le_Cbuf; positivity)
  have hKp := P.Kδ_pos
  refine ⟨max (max (max c1w c1t) (max cb (2 / P.ν0))) (max cl ((8 * P.Kδ) ^ 2 + 1)), le_trans hc1w
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))), fun c hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcw, hct⟩, hcb', hcN⟩, hccl, hc8⟩ := hc
  have hc1 : 1 < c := lt_of_lt_of_le (lt_add_of_pos_left 1 (by positivity)) hc8
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P.toCutoffParams hc1
  have hδ4 := delta_le_quarter P.toCutoffParams hc8
  have hNge := nsplit_ge P.toCutoffParams hcN
  have hN1 : (1 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := hNge.1
  have hNk : (Nsplit P.toCutoffParams c : ℝ) ≤ kTip / 4 * c := by
    have : (Nsplit P.toCutoffParams c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
    nlinarith only [this, hν, hc0]
  have hρN : ρ0 ≤ chiTilde P.toCutoffParams c (Nsplit P.toCutoffParams c) - xiStar := by
    rw [hρ0, div_le_iff₀ (by linarith : 0 < Kw)]
    have h1 := hw c hcw _ hN1 hNk
    have h2 := lam_mul_pow_ge P.toCutoffParams hcN
    unfold epsA at h1
    nlinarith only [h1, h2, he0]
  have hℓ : P.Cbuf * (c ^ (-1 : ℝ) * Real.log c) ≤ 1 / 4 := by
    have h := hb c hcb'
    rw [le_div_iff₀ (by have := P.one_le_Cbuf; positivity)] at h
    linarith only [h]
  have hx : xiStar < chiTilde P.toCutoffParams c (Nsplit P.toCutoffParams c) := by linarith only [hρN, hρ00]
  have hYp := (coshm1II_facts P hc1 hx hδ0 hδ4).1
  obtain ⟨t1, t2, t3, -, -, hav⟩ := htd c hct
  have hxle : chiTilde P.toCutoffParams c (Nsplit P.toCutoffParams c) ≤ xiStar + 1 :=
    (hav _ hN1 (by linarith)).2.1
  have heps : epsTip c (chiTilde P.toCutoffParams c (Nsplit P.toCutoffParams c)) ≤ 1 := by
    have h1 := hepsT c hc0 _ hx (by linarith)
    refine h1.trans ?_
    have h2 := hlam c hccl
    have h3 : KA * lam c / (chiTilde P.toCutoffParams c (Nsplit P.toCutoffParams c) - xiStar) ≤ 1 := by
      rw [div_le_one (by linarith)]
      have e : KA * (ρ0 / KA) = ρ0 := by field_simp
      have := mul_le_mul_of_nonneg_left h2 hKA.le
      linarith only [this, e, hρN]
    exact h3
  have hYl := hy1c P c _ hc1 hδ0 hδ4 (by linarith only [hρN]) heps
  have hY2 := coshm1II_le_two P hc1 hx hδ0 hδ4 hℓ
  set Y := coshm1II P c (chiTilde P.toCutoffParams c (Nsplit P.toCutoffParams c)) with hYdef
  have hes : etaSharp P c (Nsplit P.toCutoffParams c : ℝ) ^ 2 = Real.arcosh (1 + Y) ^ 2 / (4 * π ^ 2) := by
    unfold etaSharp; rw [div_pow, mul_pow]; ring
  have hpi := Real.pi_gt_three
  refine ⟨?_, ?_⟩
  · rw [hes]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine le_trans ?_ (arcosh_sq_ge hYp)
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [hYl, hy1]
  · rw [hes, div_le_one (by positivity)]
    have := arcosh_sq_le_25 hYp hY2
    nlinarith only [this, hpi]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.etaSharp_N_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms etaSharp_N_bounds

/-- `g ≤ η♯_k²` for `N_split ≤ k ≤ 2 N_split`, with `g` depending on `P_0` only (and `η♯_k² ≤ 1`). -/
theorem etaSharp_high_bounds (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ g : ℝ, 0 < g ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
      ∀ k : ℕ, Nsplit P0 c ≤ k → k ≤ 2 * Nsplit P0 c → g ≤ etaSharp P c (k : ℝ) ^ 2 ∧ etaSharp P c (k : ℝ) ^ 2 ≤ 1 := by
  obtain ⟨Kw, c1w, hKw, hc1w, hw⟩ := chiTilde_eps_lower P0 hν
  have hν0 := P0.ν0_pos
  set e0 : ℝ := (P0.ν0 / (2 * kTip)) ^ (2 / 3 : ℝ) with he0
  have he00 : 0 < e0 := by have := kTip_pos; positivity
  set ρ0 : ℝ := e0 / Kw with hρ0
  have hKw0 : 0 < Kw := by linarith
  have hρ00 : 0 < ρ0 := by positivity
  obtain ⟨y1, hy1, hy1c⟩ := coshm1II_lower hρ00
  obtain ⟨KA, hKA, hepsT⟩ := epsTip_le
  obtain ⟨B, Kw', hB, hKw', c1t, hc1t, htd⟩ := tilde_derivs P0 hν
  obtain ⟨cl, hcl, hlam⟩ := lam_le_of_large (show 0 < ρ0 / KA by positivity)
  refine ⟨2 * (y1 / (1 + y1)) / (4 * π ^ 2), by positivity, fun P hP => ?_⟩
  subst hP
  obtain ⟨cb, hcb, hb⟩ := ell_le_eps (show 0 < 1 / (4 * P.Cbuf) by have := P.one_le_Cbuf; positivity)
  have hKp := P.Kδ_pos
  refine ⟨max (max (max c1w c1t) (max cb (2 / P.ν0))) (max cl ((8 * P.Kδ) ^ 2 + 1)), le_trans hc1w
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))), fun c hc k hkN hk2N => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcw, hct⟩, hcb', hcN⟩, hccl, hc8⟩ := hc
  have hc1 : 1 < c := lt_of_lt_of_le (lt_add_of_pos_left 1 (by positivity)) hc8
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P.toCutoffParams hc1
  have hδ4 := delta_le_quarter P.toCutoffParams hc8
  have hNge := nsplit_ge P.toCutoffParams hcN
  have hkNr : (Nsplit P.toCutoffParams c : ℝ) ≤ k := by exact_mod_cast hkN
  have hk2Nr : (k : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hk2N
  have hN1 : (1 : ℝ) ≤ (k : ℝ) := le_trans hNge.1 hkNr
  have hNk : (k : ℝ) ≤ kTip / 4 * c := by
    have : (Nsplit P.toCutoffParams c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
    nlinarith only [this, hν, hc0, hk2Nr, kTip_pos]
  have hρN : ρ0 ≤ chiTilde P.toCutoffParams c k - xiStar := by
    rw [hρ0, div_le_iff₀ (by linarith : 0 < Kw)]
    have h1 := hw c hcw _ hN1 hNk
    have h2 := lam_mul_pow_ge P.toCutoffParams hcN
    have h3 : (Nsplit P.toCutoffParams c : ℝ) ^ (2 / 3 : ℝ) ≤ (k : ℝ) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hkNr (by norm_num)
    have h4 : lam c * (Nsplit P.toCutoffParams c : ℝ) ^ (2 / 3 : ℝ) ≤ lam c * (k : ℝ) ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left h3 (by unfold lam lambdaComb; have := kTip_pos; positivity)
    unfold epsA at h1
    nlinarith only [h1, h2, h4, he0]
  have hℓ : P.Cbuf * (c ^ (-1 : ℝ) * Real.log c) ≤ 1 / 4 := by
    have h := hb c hcb'
    rw [le_div_iff₀ (by have := P.one_le_Cbuf; positivity)] at h
    linarith only [h]
  have hx : xiStar < chiTilde P.toCutoffParams c k := by linarith only [hρN, hρ00]
  have hYp := (coshm1II_facts P hc1 hx hδ0 hδ4).1
  obtain ⟨t1, t2, t3, -, -, hav⟩ := htd c hct
  have hxle : chiTilde P.toCutoffParams c k ≤ xiStar + 1 :=
    (hav _ hN1 (by linarith)).2.1
  have heps : epsTip c (chiTilde P.toCutoffParams c k) ≤ 1 := by
    have h1 := hepsT c hc0 _ hx (by linarith)
    refine h1.trans ?_
    have h2 := hlam c hccl
    have h3 : KA * lam c / (chiTilde P.toCutoffParams c k - xiStar) ≤ 1 := by
      rw [div_le_one (by linarith)]
      have e : KA * (ρ0 / KA) = ρ0 := by field_simp
      have := mul_le_mul_of_nonneg_left h2 hKA.le
      linarith only [this, e, hρN]
    exact h3
  have hYl := hy1c P c _ hc1 hδ0 hδ4 (by linarith only [hρN]) heps
  have hY2 := coshm1II_le_two P hc1 hx hδ0 hδ4 hℓ
  set Y := coshm1II P c (chiTilde P.toCutoffParams c k) with hYdef
  have hes : etaSharp P c (k : ℝ) ^ 2 = Real.arcosh (1 + Y) ^ 2 / (4 * π ^ 2) := by
    unfold etaSharp; rw [div_pow, mul_pow]; ring
  have hpi := Real.pi_gt_three
  refine ⟨?_, ?_⟩
  · rw [hes]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine le_trans ?_ (arcosh_sq_ge hYp)
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [hYl, hy1]
  · rw [hes, div_le_one (by positivity)]
    have := arcosh_sq_le_25 hYp hY2
    nlinarith only [this, hpi]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.etaSharp_high_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms etaSharp_high_bounds

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
