module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Curve
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidPoint
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Quantile

/-!
# FIVE-U package E8, part 50: the amplitude `A(a)` and `Θ(a)` of the mid-band height (step C5.2d, steps 2', 6)

* `chiTilde_window`: `χ̃_a - ξ_* ≤ (5/2) (3 ν_0/k_tip)^{2/3}` for `1 ≤ a ≤ 3 N_split` (monotonicity of `χ̃` and `chiSh_sizes` at `3N`):
  the real-index sites of the mid band stay in the tip window of the `x`-regularity statements once `ν_0` is small;
* `ampA`: `A(a) = 2^{2/3} τ_reg(a(χ̃_a)) κ s_Ai(a)` (the exponent of `Θ = 1 - e^{-A}`; `κ s_Ai(k) = |a_k|`), `ampA_wOn`: it is `WOn (3N)` with a
  constant depending on `P` only, and `theta_wOn`: so is `Θ(a) = 1 - e^{-A(a)}`.
Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign UpperE1 FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Comb

/-- `λ a^{2/3} ≤ (ν/k_tip)^{2/3}` for `0 ≤ a ≤ ν c`. -/
lemma lam_rpow_le {c a ν : ℝ} (hc : 0 < c) (hν : 0 < ν) (ha0 : 0 ≤ a) (ha : a ≤ ν * c) :
    lam c * a ^ (2 / 3 : ℝ) ≤ (ν / kTip) ^ (2 / 3 : ℝ) := by
  have hkt := kTip_pos
  have hlam3 : lam c ^ 3 = 1 / (kTip * c) ^ 2 := lambdaComb_cube hc
  have hk3 : (a ^ (2 / 3 : ℝ)) ^ 3 = a ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha0]; norm_num
  have hu3 : ((ν / kTip) ^ (2 / 3 : ℝ)) ^ 3 = (ν / kTip) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hlam0 : 0 ≤ lam c := by unfold lam lambdaComb; positivity
  refine (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg (by positivity) _) (by norm_num : (3 : ℕ) ≠ 0)).mp ?_
  rw [mul_pow, hlam3, hk3, hu3, one_div_mul_eq_div, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : a ^ 2 ≤ (ν * c) ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have h3 : 0 ≤ kTip ^ 2 := by positivity
  nlinarith only [h2, h3, mul_nonneg h3 (sq_nonneg c)]

/-- **The tip window of the mid band over `D : OuterTipDatum`.** -/
theorem chiTildeOf_window (D : OuterStrip.OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 16) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, 1 ≤ a → a ≤ 3 * (Nsplit P c : ℝ) →
      chiTildeOf D P c a - xiStar ≤ 5 / 2 * (3 * P.ν0 / kTip) ^ (2 / 3 : ℝ) := by
  obtain ⟨C0, c1s, hc1s, hsc⟩ := UpperE6.chiTildeOf_scaleHyp D P (by linarith [kTip_pos])
  obtain ⟨K, hK, c1x, hc1x, hsz⟩ := chiShOf_sizes D.toOuterStripDatum P
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  refine ⟨max (max c1s c1x) (2 / P.ν0), le_trans hc1s ((le_max_left _ _).trans (le_max_left _ _)), fun c hc a ha haN => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcs, hcx⟩, hcN⟩ := hc
  have hc0 : 0 < c := by linarith [hc1s]
  have hNge := nsplit_ge P hcN
  have hNle : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  set N : ℝ := (Nsplit P c : ℝ) with hN
  have hs := hsc c hcs
  have hmono : MonotoneOn (chiTildeOf D P c) (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · exact fun x hx => (hs.d0 x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hs.d0 x (le_of_lt (by simpa using hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : (1 : ℝ) < x := by simpa using hx
      rw [(hs.d0 x hx'.le).deriv]
      exact (hs.pos x hx'.le).le
  have h3N : 1 ≤ 3 * N := by linarith [hNge.1]
  have hle : chiTildeOf D P c a ≤ chiTildeOf D P c (3 * N) := hmono ha h3N haN
  have heq : chiTildeOf D P c (3 * N) = chiShOf D.toOuterStripDatum P c (3 * N) := by
    unfold chiTildeOf
    rw [ite_eq_right (not_le.mpr (by linarith [hNge.1]))]
  have h3c : 3 * N ≤ kTip / 4 * c := by nlinarith only [hNle, mul_nonneg (sub_nonneg.2 hν) hc0.le, hk, hc0]
  obtain ⟨-, -, hup, -⟩ := hsz c hcx (3 * N) h3N h3c
  have hl := lam_rpow_le hc0 (by positivity : 0 < 3 * P.ν0) (by linarith : 0 ≤ 3 * N) (by nlinarith only [hNle, hc0])
  unfold epsA at hup
  linarith only [hle, heq, hup, hl]

/-- **The tip window of the mid band.** -/
theorem chiTilde_window (P : CutoffParams) (hν : P.ν0 ≤ kTip / 16) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, 1 ≤ a → a ≤ 3 * (Nsplit P c : ℝ) →
      chiTilde P c a - xiStar ≤ 5 / 2 * (3 * P.ν0 / kTip) ^ (2 / 3 : ℝ) := by
  obtain ⟨c1, hc1, hc⟩ := chiTildeOf_window OuterStrip.virasoroOuterTipDatum P hν
  refine ⟨c1, hc1, fun c hcc a ha haN => ?_⟩
  have hfun := UpperE6.chiTildeOf_virasoro_fun P (show 0 < c by linarith)
  simpa only [hfun] using hc c hcc a ha haN

/-- `χ̃^{(D)}` is increasing on `[1, ∞)` and `> ξ_*`. -/
theorem chiTildeOf_mono (D : OuterStrip.OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    MonotoneOn (chiTildeOf D P c) (Ici 1) ∧ ∀ a : ℝ, 1 ≤ a → xiStar < chiTildeOf D P c a := by
  obtain ⟨C0, c1s, hc1s, hsc⟩ := UpperE6.chiTildeOf_scaleHyp D P hν
  obtain ⟨Cx, c1a, hCx, hc1a, hlog⟩ := UpperE6.tilde_log_derivOf D P hν
  refine ⟨max c1s c1a, le_trans hc1s (le_max_left _ _), fun c hc => ⟨?_, fun a ha => (hlog c (le_trans (le_max_right _ _) hc) a ha).1⟩⟩
  have hs := hsc c (le_trans (le_max_left _ _) hc)
  refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
  · exact fun x hx => (hs.d0 x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hs.d0 x (le_of_lt (by simpa using hx))).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : (1 : ℝ) < x := by simpa using hx
    rw [(hs.d0 x hx'.le).deriv]
    exact (hs.pos x hx'.le).le

/-- `χ̃` is increasing on `[1, ∞)` and `> ξ_*`. -/
theorem chiTilde_mono (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    MonotoneOn (chiTilde P c) (Ici 1) ∧ ∀ a : ℝ, 1 ≤ a → xiStar < chiTilde P c a := by
  obtain ⟨C0, c1s, hc1s, hsc⟩ := UpperE6.chiTilde_scaleHyp P hν
  obtain ⟨Cx, c1a, hCx, hc1a, hlog⟩ := UpperE6.tilde_log_deriv P hν
  refine ⟨max c1s c1a, le_trans hc1s (le_max_left _ _), fun c hc => ⟨?_, fun a ha => (hlog c (le_trans (le_max_right _ _) hc) a ha).1⟩⟩
  have hs := hsc c (le_trans (le_max_left _ _) hc)
  refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
  · exact fun x hx => (hs.d0 x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hs.d0 x (le_of_lt (by simpa using hx))).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : (1 : ℝ) < x := by simpa using hx
    rw [(hs.d0 x hx'.le).deriv]
    exact (hs.pos x hx'.le).le

/-- **The amplitude `A^{(D)}(a) = 2^{2/3} τ_reg(a(χ̃_a^{(D)})) κ s_Ai(a)` is `WOn (3N)`** for `ν_0` small. -/
theorem ampAOf_wOn (D : OuterStrip.OuterTipDatum) :
    ∃ νs : ℝ, 0 < νs ∧ ∀ P : CutoffParams, P.ν0 ≤ νs → ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    WOn (3 * (Nsplit P c : ℝ))
      (fun a => 2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX (chiTildeOf D P c a)) * (kappaComb * airySite a)) K := by
  obtain ⟨r, δ0, Cσ, hr, hδ0, hCσ, hσ⟩ := sigma_regX
  obtain ⟨Cs, hCs⟩ := airySite_wOn
  have hk := kTip_pos
  refine ⟨min (kTip / 16) (kTip / 3 * (2 * r / 5) ^ (3 / 2 : ℝ)), lt_min (by positivity) (by positivity), fun P hν => ?_⟩
  have hν16 : P.ν0 ≤ kTip / 16 := hν.trans (min_le_left _ _)
  have hνr : 5 / 2 * (3 * P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ r := by
    have h1 : 3 * P.ν0 / kTip ≤ (2 * r / 5) ^ (3 / 2 : ℝ) := by
      rw [div_le_iff₀ hk]
      have := hν.trans (min_le_right _ _)
      nlinarith only [this, hk]
    have hν0 := P.ν0_pos
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    linarith only [h2]
  obtain ⟨c1w, hc1w, hw⟩ := chiTildeOf_window D P hν16
  obtain ⟨c1m, hc1m, hm⟩ := chiTildeOf_mono D P (by linarith)
  obtain ⟨K, c1c, hK, hc1c, hc⟩ := chiTildeOf_comp D P (by linarith)
  have hκ : 0 < kappaComb := kappaComb_pos
  have hKδ := P.Kδ_pos
  set Kf := 3 * Cσ with hKf
  set Kg := Kf * K + Kf * K ^ 2 + Kf * K with hKg
  have hKg0 : 0 ≤ Kg := by positivity
  refine ⟨Kg + Cs + 2 * Kg * Cs, max (max (max c1w c1m) (max c1c (2 / P.ν0))) ((2 * P.Kδ / δ0) ^ 2 + 2), ?_, ?_, fun c hcc => ?_⟩
  · have := (hCs 1).c0
    positivity
  · exact le_trans hc1w (le_trans ((le_max_left _ _).trans (le_max_left _ _)) (le_max_left _ _))
  simp only [max_le_iff] at hcc
  obtain ⟨⟨⟨hcw, hcm⟩, hcc1, hcN⟩, hcδ⟩ := hcc
  have hc1 : 1 < c := by nlinarith only [hcδ, sq_nonneg (2 * P.Kδ / δ0)]
  have hc0 : 0 < c := by linarith
  have hδp := delta_pos P hc1
  have hδl : delta P c < δ0 := by
    have h1 := delta_le P hc1.le
    have h2 : 2 * P.Kδ / δ0 < √c := by
      apply Real.lt_sqrt_of_sq_lt
      linarith only [hcδ]
    have h3 : 2 * P.Kδ / √c < δ0 := by
      rw [div_lt_iff₀ (Real.sqrt_pos.2 hc0)]
      rw [div_lt_iff₀ hδ0] at h2
      linarith only [h2]
    linarith only [h1, h3]
  have hNge := nsplit_ge P hcN
  obtain ⟨hmono, hxi⟩ := hm c hcm
  set u1 := chiTildeOf D P c 1 - xiStar with hu1
  have hu1p : 0 < u1 := sub_pos.2 (hxi 1 le_rfl)
  have hf := (hσ (delta P c) hδp hδl).toWeightOn hr (r / u1)
  have hg : WOn (3 * (Nsplit P c : ℝ)) (fun a => sigmaDelta (delta P c) (aOfX (chiTildeOf D P c a))) Kg := by
    have := hc c hcc1 (3 * (Nsplit P c : ℝ)) (r / u1) r (3 * Cσ) (fun s => sigmaDelta (delta P c) (aOfX (xiStar + r / s)))
      hr (div_pos hr hu1p) ⟨_, _, hf⟩ (fun a ha haN => ⟨?_, ?_⟩)
    · refine this.congr_pos fun a _ => ?_
      rw [div_div_cancel₀ hr.ne', add_sub_cancel]
    · rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hr.ne']
      exact sub_le_sub_right (hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ha) ha) _
    · exact (hw c hcw a ha haN).trans hνr
  have h2 := (hg.const_mul (2 ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ)) (by positivity))
  have h3 := (hCs (3 * (Nsplit P c : ℝ))).const_mul kappaComb hκ
  refine (h2.mul h3).congr_pos fun a _ => ?_
  unfold tauReg
  ring

/-- **`Θ^{(D)}(a) = 1 - e^{-A^{(D)}(a)}` is `WOn (3N)`.** -/
theorem thetaAOf_wOn (D : OuterStrip.OuterTipDatum) :
    ∃ νs : ℝ, 0 < νs ∧ ∀ P : CutoffParams, P.ν0 ≤ νs → ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    WOn (3 * (Nsplit P c : ℝ))
      (fun a => 1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX (chiTildeOf D P c a)) * (kappaComb * airySite a)))) K := by
  obtain ⟨νs, hνs, h⟩ := ampAOf_wOn D
  refine ⟨νs, hνs, fun P hν => ?_⟩
  obtain ⟨K, c1, hK, hc1, hc⟩ := h P hν
  exact ⟨K + 2 * K ^ 2, c1, by positivity, hc1, fun c hcc => (hc c hcc).one_sub_exp_neg⟩

/-- **The amplitude `A(a) = 2^{2/3} τ_reg(a(χ̃_a)) κ s_Ai(a)` is `WOn (3N)`** for `ν_0` small (a universal bound `ν_*`). -/
theorem ampA_wOn : ∃ νs : ℝ, 0 < νs ∧ ∀ P : CutoffParams, P.ν0 ≤ νs → ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    WOn (3 * (Nsplit P c : ℝ))
      (fun a => 2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX (chiTilde P c a)) * (kappaComb * airySite a)) K := by
  obtain ⟨νs, hνs, h⟩ := ampAOf_wOn OuterStrip.virasoroOuterTipDatum
  refine ⟨νs, hνs, fun P hν => ?_⟩
  obtain ⟨K, c1, hK, hc1, hc⟩ := h P hν
  refine ⟨K, c1, hK, hc1, fun c hcc => ?_⟩
  have hfun := UpperE6.chiTildeOf_virasoro_fun P (show 0 < c by linarith)
  simpa only [hfun] using hc c hcc

/-- **`Θ(a) = 1 - e^{-A(a)}` is `WOn (3N)`.** -/
theorem thetaA_wOn : ∃ νs : ℝ, 0 < νs ∧ ∀ P : CutoffParams, P.ν0 ≤ νs → ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    WOn (3 * (Nsplit P c : ℝ))
      (fun a => 1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX (chiTilde P c a)) * (kappaComb * airySite a)))) K := by
  obtain ⟨νs, hνs, h⟩ := ampA_wOn
  refine ⟨νs, hνs, fun P hν => ?_⟩
  obtain ⟨K, c1, hK, hc1, hc⟩ := h P hν
  exact ⟨K + 2 * K ^ 2, c1, by positivity, hc1, fun c hcc => (hc c hcc).one_sub_exp_neg⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.chiTilde_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chiTilde_window

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.chiTilde_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chiTilde_mono

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.ampA_wOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ampA_wOn

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.thetaA_wOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thetaA_wOn

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
