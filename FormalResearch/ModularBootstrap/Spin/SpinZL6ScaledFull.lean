module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL6Scaled
public import FormalResearch.ModularBootstrap.Spin.SpinZTipCompact

/-!
# SPIN-Z Part L (L6): `eq:L-scaled-tip` on the paper's full parameter range

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.3a
(`spinnotes:L3a`): for `0 ≤ Δ ≤ 5·10⁻⁵`, `0 ≤ δ = κ_* - κ ≤ 10⁻⁴`, `d = δ + Δ²`,
`|H_j(b')| e^{12 a L_Δ(b')} ≤ C a^P d^{-P} e^{-c a d^{3/2}} M[Φ]`  for `|b' - b_t| ≤ ε² d / 4`.

`SpinZL6Scaled.spinZ_scaledTip` proves this for `δ, Δ ≤ η` with `η` existential (the
neighbourhood of `(A, Δ) = (1, 0)` of `tip_uniform`).  Here the tip expansion is taken from the
compact version `tip_uniform_compact` on `A ∈ [1/9, 1]`, `Δ ∈ [0, 1/20000]`: along the range
`b_t = b_t(κ_* - δ, Δ) ∈ [1/9, ξ_*]` (`btOf_facts`, `bt² > 1/70`), `A = sinh²(π b_t) ∈ [1/9, 1]`,
and only a uniform bound on `‖c₃(A, Δ)‖` enters the exponent.  The remainder of the proof is the
proof of `spinZ_scaledTip` verbatim, so `spinZ_scaledTip` is the corollary with
`η = 1/20000`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

lemma aOfBt_ge_ninth {bt : ℝ} (h : 1 / 9 ≤ bt) : 1 / 9 ≤ aOfBt bt := by
  unfold aOfBt
  have hs : π * bt ≤ Real.sinh (π * bt) := Real.self_le_sinh_iff.2 (by positivity)
  have h1 : 1 / 3 ≤ π * bt := by nlinarith [Real.pi_gt_three]
  nlinarith

/-- **`eq:L-scaled-tip` of Lemma L.3a for the `P_4` symbol, on the paper's full range.**
There are absolute constants `C, c, ε > 0` and `m ∈ ℕ` such that for `0 ≤ δ = κ_* - κ ≤ 10⁻⁴`,
`Δ = j/(2a) ≤ 1/20000`, `d = δ + Δ² > 0`, `b_t = b_t(κ, Δ)` and every `b'` with
`|b' - b_t| ≤ ε² d / 4`,
`|H_j(b')| e^{12 a L_Δ(b')} ≤ C N² μ a² log(2+a) M[Φ] · d^{-m} · exp(-c a d^{3/2})`
(`d^{3/2} = d √d`; `N² μ a² log(2+a) ≤ 2a⁶` for `N + μ ≤ a`, see `spinZ_scaledTip_poly_full`).
Same proof as `spinZ_scaledTip`, with `tip_uniform_compact` in place of `tip_uniform`; only the
certified enclosures `SpinZEnclosures` are assumed. -/
theorem spinZ_scaledTip_full (E : SpinZEnclosures) :
    ∃ C ε c : ℝ, ∃ m : ℕ, 0 < C ∧ 0 < ε ∧ 0 < c ∧
      ∀ {a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {δ Δ d : ℝ}, 100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ →
        (N + μ : ℝ) ≤ a → SpinTestClass a Φ → Δ = (j : ℝ) / (2 * a) → 0 ≤ δ → δ ≤ 1 / 10000 → Δ ≤ 1 / 20000 →
        d = δ + Δ ^ 2 → 0 < d →
        ∀ {b' : ℂ}, ‖b' - ((btOf (kappaStar - δ) Δ : ℝ) : ℂ)‖ ≤ ε ^ 2 * d / 4 →
          ‖tipRow a Φ N μ j Δ b'‖ ≤
            C * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * (d ^ m)⁻¹ *
              Real.exp (-(c * a * (d * √d))) := by
  have hk : K1PosHyp := E.k1_pos
  obtain ⟨r, Mt, Nt, Cc, hr, hr1, hCc, hTU⟩ :=
    tip_uniform_compact (A₁ := 1 / 9) (A₂ := 1) (Δ₂ := 1 / 20000) (by norm_num) (by norm_num)
      (by norm_num)
  obtain ⟨v₁, Ccap, KS, KE, hv₁, hv₁h, hCcap, hKS, hKE, hW⟩ := p4_witnesses E
  have hξ := xiStar_pos
  obtain ⟨CA, PA, ζA, K', hCA, hPA, hζA, hK', hA⟩ := tip_average_scaled_p4 hk
    (bt_lo := 1 / 9) (B0 := xiStar) (r := r) (Mt := Mt) (Nt := Nt) (v0 := v₁) (by norm_num)
    hξ.le hr hv₁ (by linarith)
  obtain ⟨CB, PB, ζB, hCB, hPB, hζB, hB⟩ := tip_average_scaled_plain (B0 := xiStar) (r := r)
    (Mt := Mt) (Nt := Nt) hξ.le hr
  have hπ := Real.pi_pos
  set vc : ℝ := 2 * π * Real.tanh (π / 9) with hvcdef
  have hvc : 0 < vc := by
    have := tanh_pos_of_pos (show 0 < π / 9 by positivity)
    positivity
  set Mc : ℝ := 48 * π with hMcdef
  have hMc : 0 < Mc := by positivity
  set ζ0 : ℝ := min ζA ζB with hζ0def
  have hζ0 : 0 < ζ0 := lt_min hζA hζB
  have hCb0 : 0 ≤ tipCbound r Mt Nt := by
    have h1 := (hTU 1 0 (by norm_num) le_rfl le_rfl (by norm_num)).1
    exact tipCbound_nonneg h1
  set D3m : ℝ := Cc + tipCbound r Mt Nt + 7 * π with hD3mdef
  have hD3m : 0 ≤ D3m := by positivity
  set D2m : ℝ := max (6 / v₁ ^ 2) 1 * ((Ccap + 547 / 100 * π) + K') with hD2mdef
  have hD2m : 0 ≤ D2m := by positivity
  obtain ⟨ε, c, Kc, hε0, hε5, hc, hKc, hε2, hεq, hfin⟩ := finish_exp hvc hMc hζ0 hD3m hD2m
  set m : ℕ := ⌈max 1 (max PA PB)⌉₊ with hmdef
  have hmA : max 1 PA ≤ (m : ℝ) :=
    (max_le_max le_rfl (le_max_left _ _)).trans (Nat.le_ceil _)
  have hmB : max 1 PB ≤ (m : ℝ) :=
    (max_le_max le_rfl (le_max_right _ _)).trans (Nat.le_ceil _)
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := (le_max_left _ _).trans (Nat.le_ceil _)
    exact_mod_cast this
  refine ⟨max CA CB * Kc ^ m, ε, c, m, by positivity, hε0, hc, ?_⟩
  intro a N μ j Φ δ Δ d ha hN hN1 hμ hNμ hΦ hΔdef hδ0 hδη hΔη hd hd0 b' hb'
  subst hΔdef
  subst hd
  set Δ : ℝ := (j : ℝ) / (2 * a) with hΔ
  have ha0 : 0 < a := by linarith
  have hΔ0 : 0 ≤ Δ := by positivity
  have hδ1 : δ ≤ 1 / 10000 := hδη
  have hΔ1 : Δ ≤ 1 / 20000 := hΔη
  have hΔ2 : Δ ≤ 2 / 25 := by linarith
  have hκ : kappaStar - δ ∈ Icc (kappaStar - 1 / 10000) kappaStar :=
    ⟨by linarith, by linarith⟩
  obtain ⟨hb0, hbx, hb2, hsq⟩ := btOf_facts hκ.1 hκ.2 hΔ0 hΔ1
  set bt : ℝ := btOf (kappaStar - δ) Δ with hbtdef
  have hbt19 : 1 / 9 ≤ bt := by
    by_contra h
    have h := not_le.mp h
    nlinarith only [h, hb0, hb2, mul_pos (sub_pos.2 h) (by positivity : 0 < 1 / 9 + bt)]
  have hAle : aOfBt bt ≤ 1 := aOfBt_le_one hb0 hbx
  have hAge : 1 / 9 ≤ aOfBt bt := aOfBt_ge_ninth hbt19
  obtain ⟨hH, hc3n⟩ := hTU (aOfBt bt) Δ hAge hAle hΔ0 hΔ1
  have hd1 : δ + Δ ^ 2 ≤ 1 := by
    nlinarith only [hδ1, hΔ1, hΔ0, mul_nonneg hΔ0 (sub_nonneg.2 hΔ1)]
  have hvc' : vc ≤ 2 * π * Real.tanh (π * bt) :=
    mul_le_mul_of_nonneg_left (tanh_pi_ninth_le hbt19) (by positivity)
  have hM' : 24 * π * (1 + aOfBt bt) ≤ Mc := by
    rw [hMcdef]; nlinarith only [mul_nonneg hπ.le (sub_nonneg.2 hAle)]
  have hεd : ε ^ 2 * (δ + Δ ^ 2) ≤ vc / (64 * Mc) :=
    (mul_le_mul_of_nonneg_left hd1 (sq_nonneg ε)).trans (by linarith [hε2])
  have hρbt : 2 * (ε ^ 2 * (δ + Δ ^ 2)) < bt := by
    have h1 : ε ^ 2 ≤ 1 / 25 := by nlinarith only [hε5, hε0]
    have h2 : ε ^ 2 * (δ + Δ ^ 2) ≤ ε ^ 2 * 1 := mul_le_mul_of_nonneg_left hd1 (sq_nonneg ε)
    linarith only [h1, h2, hbt19]
  have hsqrt : √Mc * √(ε ^ 2 * (δ + Δ ^ 2)) ≤ ζ0 := by
    rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε0.le]
    have hs1 : √(δ + Δ ^ 2) ≤ 1 := Real.sqrt_le_one.2 hd1
    calc √Mc * (ε * √(δ + Δ ^ 2)) ≤ √Mc * (ε * 1) := by
          gcongr
      _ ≤ ζ0 := by linarith only [hεq]
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hMdef
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hL1 := log_two_add_ge_one ha
  set T : ℝ := (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * M with hTdef
  have hT0 : 0 ≤ T := by positivity
  have hExp0 : 0 ≤ Real.exp (-(c * a * ((δ + Δ ^ 2) * √(δ + Δ ^ 2)))) := (Real.exp_pos _).le
  have hdm0 : 0 ≤ ((δ + Δ ^ 2) ^ m)⁻¹ := inv_nonneg.2 (pow_nonneg hd0.le m)
  by_cases hΔδ : Δ ≤ δ
  · -- plain slice `δ ≥ Δ`
    have hσ : 2 * (δ + Δ ^ 2) ≤ -(12 * szC1 bt Δ) := by
      have := szF12_le_neg_two_d E.k4a_quad (by linarith) hΔ0 hΔ1 hΔδ
      have h12 : szF12 (kappaStar - δ) Δ = 12 * szC1 bt Δ := rfl
      linarith
    have h1 := hB ha hN hN1 hμ hNμ (by linarith : Δ ≤ 1) hΦ hb0 hbx hH hvc hvc' hM' hd0 hε0 hεd hρbt
      (hsqrt.trans (min_le_right _ _)) (cs := 2) (m := m) (by norm_num) hσ hmB hb'
    have hD3 : 0 ≤ ‖tipC3 (tipG (aOfBt bt) Δ) (tipF (aOfBt bt) Δ)‖ + tipCbound r Mt Nt :=
      add_nonneg (norm_nonneg _) hCb0
    have hD3le : ‖tipC3 (tipG (aOfBt bt) Δ) (tipF (aOfBt bt) Δ)‖ + tipCbound r Mt Nt ≤ D3m := by
      rw [hD3mdef]; linarith only [hc3n, hπ]
    have h2 := hfin (d := δ + Δ ^ 2) (a := a) (D3 := ‖tipC3 (tipG (aOfBt bt) Δ) (tipF (aOfBt bt) Δ)‖ +
      tipCbound r Mt Nt) (D2 := 0) (B := CB * T) (m := m) hd0 hd1 ha0.le hD3 hD3le le_rfl
      (by positivity) (mul_nonneg hCB.le hT0)
    refine (h1.trans h2).trans ?_
    have := comb_le (C1 := CB) (C := max CA CB) (T := T) (Kc := Kc ^ m)
      (dm := ((δ + Δ ^ 2) ^ m)⁻¹) (E := Real.exp (-(c * a * ((δ + Δ ^ 2) * √(δ + Δ ^ 2)))))
      (le_max_right _ _) hT0 (pow_nonneg hKc.le m) hdm0 hExp0
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
  · -- `P_4` regime `δ < Δ`
    have hδΔ : δ < Δ := not_le.mp hΔδ
    have hΔpos : 0 < Δ := hδ0.trans_lt hδΔ
    obtain ⟨Em, Eh, Tm, hTm_m, hEh_m, hEm, hTm, hdom, hTm0, hScap, hEcap, hSi, hEi, hSB, hsig, hEn,
      hBS⟩ := hW δ Δ hδ0 hδΔ.le hΔpos hΔ1
    have hκ2 : 0 < kappaStar - δ - 2 * Δ := by
      have : 0 < (kappaStar - δ - 2 * Δ) / 4 := hsq ▸ pow_pos hb0 2
      linarith
    have hD : CircleData (kappaStar - δ) a N μ j Φ Em Eh Tm (KS * Δ) (KE * Δ) :=
      ⟨ha, hN, hN1, hμ, hNμ, hΔ2, hκ2, hΦ, hEm, hTm, hTm_m, hEh_m, hdom, mul_nonneg hKS hΔ0,
        mul_nonneg hKE hΔ0, hScap, hEcap⟩
    have hB1 : 0 ≤ Ccap * Δ ^ 2 := by positivity
    have hσ2 : 2 * (δ + Δ ^ 2) ≤ circleSigma bt Δ Tm Eh := by linarith only [hsig, hd0]
    have h1 := hA hD hbt19 hbx hH hB1 hSi hEi hSB hvc hvc' hM' hd0 hε0 hεd hρbt
      (hsqrt.trans (min_le_left _ _)) (cs := 2) (m := m) (by norm_num) hσ2 hmA hb'
    have hD3 : 0 ≤ circleD3 r Mt Nt bt Δ Eh := by
      unfold circleD3
      have h2 : 0 ≤ ∫ s in Ioo (0 : ℝ) 1, |Eh s| := integral_nonneg fun _ => abs_nonneg _
      exact add_nonneg (add_nonneg (norm_nonneg _) hCb0) h2
    have hD3le : circleD3 r Mt Nt bt Δ Eh ≤ D3m := by
      unfold circleD3
      rw [hD3mdef]; linarith only [hc3n, hEn, hπ]
    have hD2 : 0 ≤ circleD2 v₁ (Ccap * Δ ^ 2) K' Δ Tm := by
      unfold circleD2
      have h2 : 0 ≤ ∫ v in Ioo (0 : ℝ) 1, |Tm v| / v ^ 2 :=
        integral_nonneg fun v => by positivity
      positivity
    have hD2le : circleD2 v₁ (Ccap * Δ ^ 2) K' Δ Tm ≤ D2m * √(δ + Δ ^ 2) := by
      rw [hD2mdef]
      exact circleD2_le_sqrt hv₁ hK' hΔ0 (by linarith) hδ0 (by positivity) hTm0 hB1 hBS
    have h2 := hfin (d := δ + Δ ^ 2) (a := a) (D3 := circleD3 r Mt Nt bt Δ Eh)
      (D2 := circleD2 v₁ (Ccap * Δ ^ 2) K' Δ Tm) (B := CA * T) (m := m) hd0 hd1 ha0.le hD3 hD3le hD2
      hD2le (mul_nonneg hCA.le hT0)
    refine (h1.trans h2).trans ?_
    have := comb_le (C1 := CA) (C := max CA CB) (T := T) (Kc := Kc ^ m)
      (dm := ((δ + Δ ^ 2) ^ m)⁻¹) (E := Real.exp (-(c * a * ((δ + Δ ^ 2) * √(δ + Δ ^ 2)))))
      (le_max_left _ _) hT0 (pow_nonneg hKc.le m) hdm0 hExp0
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))

/-- **`eq:L-scaled-tip` in the paper's `a^P` form, full range** (`N + μ ≤ a`):
`|H_j(b')| e^{12 a L_Δ(b')} ≤ C a⁶ d^{-m} e^{-c a d^{3/2}} M[Φ]`. -/
theorem spinZ_scaledTip_poly_full (E : SpinZEnclosures) :
    ∃ C ε c : ℝ, ∃ m : ℕ, 0 < C ∧ 0 < ε ∧ 0 < c ∧
      ∀ {a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {δ Δ d : ℝ}, 100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ →
        (N + μ : ℝ) ≤ a → SpinTestClass a Φ → Δ = (j : ℝ) / (2 * a) → 0 ≤ δ → δ ≤ 1 / 10000 →
        Δ ≤ 1 / 20000 → d = δ + Δ ^ 2 → 0 < d →
        ∀ {b' : ℂ}, ‖b' - ((btOf (kappaStar - δ) Δ : ℝ) : ℂ)‖ ≤ ε ^ 2 * d / 4 →
          ‖tipRow a Φ N μ j Δ b'‖ ≤
            C * a ^ 6 * (d ^ m)⁻¹ * Real.exp (-(c * a * (d * √d))) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C, ε, c, m, hC, hε, hc, h⟩ := spinZ_scaledTip_full E
  refine ⟨2 * C, ε, c, m, by positivity, hε, hc, ?_⟩
  intro a N μ j Φ δ Δ d ha hN hN1 hμ hNμ hΦ hΔ hδ0 hδη hΔη hd hd0 b' hb'
  have h1 := h ha hN hN1 hμ hNμ hΦ hΔ hδ0 hδη hΔη hd hd0 hb'
  have hpre := prefactor_le_a_pow ha hNμ
  have hM0 : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := integral_nonneg fun _ => abs_nonneg _
  have hdm0 : 0 ≤ (d ^ m)⁻¹ := inv_nonneg.2 (pow_nonneg hd0.le m)
  have hE0 := (Real.exp_pos (-(c * a * (d * √d)))).le
  refine h1.trans ?_
  have := mul_le_mul_of_nonneg_right hpre hM0
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hC.le)
    (mul_nonneg hdm0 hE0)
  calc C * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
        ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * (d ^ m)⁻¹ * Real.exp (-(c * a * (d * √d)))
      = C * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
        ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * ((d ^ m)⁻¹ * Real.exp (-(c * a * (d * √d)))) := by
        ring
    _ ≤ C * (2 * a ^ 6 * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
        ((d ^ m)⁻¹ * Real.exp (-(c * a * (d * √d)))) := h3
    _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_scaledTip_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_scaledTip_full

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_scaledTip_poly_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_scaledTip_poly_full

end FormalResearch.ModularBootstrap.Spin.SpinZ
