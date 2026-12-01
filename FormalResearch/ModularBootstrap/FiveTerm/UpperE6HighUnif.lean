module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5HiClose

/-!
# FIVE-U package E6, S8: `high_close` with the constant chosen before the buffers

`high_close_unif`: the statement of `UpperE8.high_close` with `∃ C` placed before `∀ P` (`P.toCutoffParams = P0`); the
constant is `72 K_m C_z / ν_0`, which depends on `P0` only (`C_buf, C_I, n_0` enter through the threshold `c_1` only).  This
is the uniformity needed by the floor clause of `E6` (floor constant before the buffers).  Proof: that of `high_close`
(copied verbatim, since `UpperE8*` is not edited from this lane).  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open UpperDesign UpperE1 OuterStrip FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.FiveTerm.UpperE8

theorem high_close_unif (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ k : ℕ, Nsplit P.toCutoffParams c < k → k ≤ 2 * Nsplit P.toCutoffParams c →
      |eta P c k ^ 2 - etaSharp P c k ^ 2| ≤ C * (c ^ (-1 : ℝ) * Real.log c) := by
  obtain ⟨Cz, hCz, c1z, hc1z, hz⟩ := taper_zeroth P0 hν
  obtain ⟨Ks, hKs, c1s, hc1s, hsz⟩ := chiSh_sizes P0
  obtain ⟨Kw, c1w, hKw, hc1w, hw⟩ := chiTilde_eps_lower P0 hν
  obtain ⟨B, Kw', hB, hKw', c1t, hc1t, htd⟩ := tilde_derivs P0 hν
  obtain ⟨cA, hcA⟩ := Acoef_le_one
  have hν0 := P0.ν0_pos
  set Km : ℝ := max Ks Kw with hKm
  have hKm0 : 0 < Km := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨72 * Km * Cz / P0.ν0, by positivity, fun P hP => ?_⟩
  subst hP
  have hCb1 := P.one_le_Cbuf
  obtain ⟨cb, hcb, hb⟩ := ell_le_eps (show 0 < 1 / (4 * P.Cbuf) by positivity)
  have hKp := P.Kδ_pos
  refine ⟨max (max (max c1z c1s) (max c1w c1t)) (max (max cA cb)
    (max (max (2 / P.ν0) ((8 * P.Kδ) ^ 2 + 1)) (max (2 * ((P.n0 : ℝ) + 1) / P.ν0) (Real.exp 1 + 1)))),
    le_trans hc1z ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))), fun c hc k hkN hk2N => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcz, hcs⟩, hcw, hct⟩, ⟨hcA', hcb'⟩, ⟨hcN, hc8⟩, hcn, hce⟩ := hc
  have hc1 : 1 < c := lt_of_lt_of_le (lt_add_of_pos_left 1 (by positivity)) hc8
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P.toCutoffParams hc1
  have hδ4 := delta_le_quarter P.toCutoffParams hc8
  have hNge := nsplit_ge P.toCutoffParams hcN
  have hNle : (Nsplit P.toCutoffParams c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hℓ : P.Cbuf * (c ^ (-1 : ℝ) * Real.log c) ≤ 1 / 4 := by
    have h := hb c hcb'
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h]
  have hlog1 : 1 ≤ Real.log c := by
    rw [Real.le_log_iff_exp_le hc0]; linarith
  have hkN' : (Nsplit P.toCutoffParams c : ℝ) < k := by exact_mod_cast hkN
  have hk2N' : (k : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by exact_mod_cast hk2N
  have hk1 : (1 : ℝ) ≤ k := by linarith [hNge.1]
  have hk0 : (0 : ℝ) < k := by linarith
  have hkc : (k : ℝ) ≤ kTip / 4 * c := by nlinarith only [hk2N', hNle, hν, hc0, kTip_pos]
  have hn0 : ¬ k ≤ P.n0 := by
    intro h
    have h3 : 2 * ((P.n0 : ℝ) + 1) ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hcn; linarith
    have : (k : ℝ) ≤ P.n0 := by exact_mod_cast h
    nlinarith only [hNge.2, h3, this, hkN']
  have hcosh : coshm1 P c k = coshm1II P c (chiSh P.toCutoffParams c k) := by
    unfold coshm1
    rw [if_neg hn0, if_neg (by omega)]
  obtain ⟨t1, t2, t3, -, -, hav⟩ := htd c hct
  have hxt : xiStar < chiTilde P.toCutoffParams c k := by
    have h1 : 0 < Kw' / c := div_pos (by linarith) hc0
    linarith [(hav k hk1 hk2N').1]
  obtain ⟨hxs, hsl, -, -, -, -, -, -, -, -⟩ := hsz c hcs k hk1 hkc
  have hwl := hw c hcw k hk1 hkc
  have hep : 0 < epsA c k := epsA_pos hc0 hk0
  set ρ0 : ℝ := epsA c k / Km with hρ0
  have hρ00 : 0 < ρ0 := by positivity
  have hρs : xiStar + ρ0 ≤ chiSh P.toCutoffParams c k := by
    have h1 : ρ0 ≤ epsA c k / Ks := div_le_div_of_nonneg_left hep.le (by linarith) (le_max_left _ _)
    have h2 : epsA c k / Ks ≤ chiSh P.toCutoffParams c k - xiStar := by
      rw [div_le_iff₀ (by linarith)]
      have := (inv_mul_le_iff₀ (by linarith : 0 < Ks)).mp hsl
      linarith only [this]
    linarith only [h1, h2]
  have hρt : xiStar + ρ0 ≤ chiTilde P.toCutoffParams c k := by
    have h1 : ρ0 ≤ epsA c k / Kw := div_le_div_of_nonneg_left hep.le (by linarith) (le_max_right _ _)
    have h2 : epsA c k / Kw ≤ chiTilde P.toCutoffParams c k - xiStar := by
      rw [div_le_iff₀ (by linarith)]; linarith only [hwl]
    linarith only [h1, h2]
  have hlip := coshm1II_lip P hc1 hρ00 hδ0 hδ4 hℓ (hcA c hcA') hρs hρt
  have hY := (coshm1II_facts P hc1 hxt hδ0 hδ4).1
  have hX := (coshm1II_facts P hc1 (lt_of_le_of_lt (by linarith) hxs : xiStar < chiSh P.toCutoffParams c k) hδ0 hδ4).1
  have hX' : 0 < coshm1 P c k := by rw [hcosh]; exact hX
  have hdif := hz c hcz k hk1 hk2N'
  rw [eta_sq_eq P c k hX']
  have hes : etaSharp P c (k : ℝ) ^ 2 = Real.arcosh (1 + coshm1II P c (chiTilde P.toCutoffParams c k)) ^ 2 / (4 * π ^ 2) := by
    unfold etaSharp; rw [div_pow, mul_pow]; ring
  rw [hes, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * π ^ 2), div_le_iff₀ (by positivity)]
  have hL := arcosh_sq_lip hX' hY
  -- `18/ρ0 · |χ̃ - χ^sh| ≤ 36 K_m C_z / k`
  set q : ℝ := (k : ℝ) ^ (-(1 / 3) : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hk0 _
  have hq1 : q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk1 (by norm_num)
  have e2 : (k : ℝ) ^ (-(2 / 3) : ℝ) = q ^ 2 := rpow_eq_pow hk0.le _ 2 _ (by norm_num)
  have e4 : (k : ℝ) ^ (-(4 / 3) : ℝ) = q ^ 4 := rpow_eq_pow hk0.le _ 4 _ (by norm_num)
  have e3 : (k : ℝ) ^ (-1 : ℝ) = q ^ 3 := rpow_eq_pow hk0.le _ 3 _ (by norm_num)
  have e23 : (k : ℝ) ^ (2 / 3 : ℝ) * q ^ 2 = 1 := by
    rw [← e2, ← Real.rpow_add hk0]; norm_num
  have hcl : c ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1.le (by norm_num)
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  have hdif' : |chiTilde P.toCutoffParams c k - chiSh P.toCutoffParams c k| ≤ Cz * lam c * (q ^ 4 + q ^ 2) := by
    refine hdif.trans ?_
    rw [e4, e2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : c ^ (-(2 / 3) : ℝ) * q ^ 2 ≤ 1 * q ^ 2 := mul_le_mul_of_nonneg_right hcl (by positivity)
    linarith only [this]
  have hkq : q ^ 3 * k = 1 := by
    have h := Real.rpow_add hk0 (-1 : ℝ) 1
    rw [Real.rpow_one] at h
    rw [← e3, ← h]; norm_num
  have hkinv : q ^ 3 ≤ 2 / (P.ν0 * c) := by
    have h1 : P.ν0 * c / 2 ≤ k := by linarith only [hNge.2, hkN']
    rw [le_div_iff₀ (by positivity)]
    have : q ^ 3 * (P.ν0 * c / 2) ≤ q ^ 3 * k := mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith only [this, hkq]
  have hcore : 18 / ρ0 * |chiSh P.toCutoffParams c k - chiTilde P.toCutoffParams c k| ≤ 36 * Km * Cz * q ^ 3 := by
    rw [abs_sub_comm]
    have h1 : 18 / ρ0 * |chiTilde P.toCutoffParams c k - chiSh P.toCutoffParams c k| ≤
        18 / ρ0 * (Cz * lam c * (q ^ 4 + q ^ 2)) := mul_le_mul_of_nonneg_left hdif' (by positivity)
    refine h1.trans ?_
    have hρe : 18 / ρ0 = 18 * Km * q ^ 2 / lam c := by
      rw [hρ0]; unfold epsA
      have : (k : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hk0 _).ne'
      field_simp
      nlinarith only [e23]
    rw [hρe]
    have : 18 * Km * q ^ 2 / lam c * (Cz * lam c * (q ^ 4 + q ^ 2)) = 18 * Km * Cz * (q ^ 6 + q ^ 4) := by
      field_simp
    rw [this]
    have h6 : q ^ 6 ≤ q ^ 3 := pow_le_pow_of_le_one hq0.le hq1 (by norm_num)
    have h4 : q ^ 4 ≤ q ^ 3 := pow_le_pow_of_le_one hq0.le hq1 (by norm_num)
    have : 0 ≤ 18 * Km * Cz := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add h6 h4) this]
  have hfin : |coshm1II P c (chiSh P.toCutoffParams c k) - coshm1II P c (chiTilde P.toCutoffParams c k)| ≤
      36 * Km * Cz * q ^ 3 := hlip.trans hcore
  have hl0 : 0 ≤ c ^ (-1 : ℝ) * Real.log c := by
    have := Real.rpow_pos_of_pos hc0 (-1 : ℝ)
    positivity
  have hcc : c ^ (-1 : ℝ) ≤ c ^ (-1 : ℝ) * Real.log c := by
    nlinarith only [hlog1, Real.rpow_pos_of_pos hc0 (-1 : ℝ)]
  have hcinv : 1 / c ≤ c ^ (-1 : ℝ) * Real.log c := by
    have h' : c⁻¹ = c ^ (-1 : ℝ) := (Real.rpow_neg_one c).symm
    rw [one_div, h']; exact hcc
  have h2c : q ^ 3 ≤ 2 / P.ν0 * (c ^ (-1 : ℝ) * Real.log c) := by
    refine hkinv.trans ?_
    have : 2 / (P.ν0 * c) = 2 / P.ν0 * (1 / c) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hcinv (by positivity)
  have hpi := Real.pi_gt_three
  have hp2 : (2 : ℝ) ≤ 4 * π ^ 2 := by nlinarith only [hpi]
  have hC : 36 * Km * Cz * q ^ 3 ≤ 36 * Km * Cz * (2 / P.ν0 * (c ^ (-1 : ℝ) * Real.log c)) :=
    mul_le_mul_of_nonneg_left h2c (by positivity)
  have hbig : 0 ≤ 72 * Km * Cz / P.ν0 * (c ^ (-1 : ℝ) * Real.log c) := by positivity
  have hfin' : 2 * |coshm1 P c k - coshm1II P c (chiTilde P.toCutoffParams c k)| ≤
      2 * (72 * Km * Cz / P.ν0 * (c ^ (-1 : ℝ) * Real.log c)) := by
    rw [hcosh]
    have e : 72 * Km * Cz / P.ν0 * (c ^ (-1 : ℝ) * Real.log c) = 36 * Km * Cz * (2 / P.ν0 * (c ^ (-1 : ℝ) * Real.log c)) := by
      ring
    rw [e]
    linarith only [hfin, hC]
  have := mul_le_mul_of_nonneg_left hp2 hbig
  linarith only [hL, hfin', this]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.high_close_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms high_close_unif

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
