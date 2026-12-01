module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombQuad
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Cl5
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimatesA5

/-! Charge scaling for the comb quadrature and the first-sample weight. -/

@[expose] public section

open Filter Set Metric Complex
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowRate

open UpperDesign UpperE8 FormalResearch.Special

theorem first_sample_amplitude_bound {P : CutoffParams} {c M ρ g₁ : ℝ} {A : ℂ → ℂ}
    (hc : 1 ≤ c) (hM : 0 ≤ M) (hlam : 0 ≤ lam c) (hlam1 : lam c ≤ 1)
    (hlog : 1 ≤ Real.log c) (hδ : delta P c ≤ 1)
    (hρ : |airyZero 1| < ρ)
    (hg : |g₁ - g1GeoZero| ≤ M * delta P c)
    (hjet : ∀ u ∈ ball (0 : ℂ) ρ,
      ‖A u - 1 - (lam c : ℂ) * ((cSmTip : ℂ) - (g₁ : ℂ) * u / (kappaComb : ℂ))‖ ≤
        M * (lam c ^ 2 * (1 + ‖u‖ ^ 2) + c⁻¹)) :
    |(A (airyZero 1 : ℂ)).re - 1| ≤
      (M * (2 + |airyZero 1| ^ 2) + |cSmTip| +
        (|g1GeoZero| + M) * |airyZero 1| / kappaComb) * (lam c + c⁻¹ * Real.log c) := by
  let u : ℂ := (airyZero 1 : ℂ)
  let jet : ℂ := (lam c : ℂ) * ((cSmTip : ℂ) - (g₁ : ℂ) * u / (kappaComb : ℂ))
  have hu : ‖u‖ = |airyZero 1| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hJ := hjet u (by rw [mem_ball_zero_iff, hu]; exact hρ)
  change ‖A u - 1 - jet‖ ≤ _ at hJ
  have hgb : |g₁| ≤ |g1GeoZero| + M := by
    have hp := mul_le_mul_of_nonneg_left hδ hM
    have hg' := (abs_sub_abs_le_abs_sub g₁ g1GeoZero).trans hg
    linarith only [hp, hg']
  have hk := kappaComb_pos
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hci : 0 ≤ c⁻¹ := (inv_pos.mpr hc0).le
  have hcil : c⁻¹ ≤ c⁻¹ * Real.log c := by
    exact le_mul_of_one_le_right hci hlog
  have hlamsq : lam c ^ 2 ≤ lam c := by nlinarith only [mul_nonneg hlam (sub_nonneg.mpr hlam1)]
  have hJet : ‖jet‖ ≤ lam c *
      (|cSmTip| + (|g1GeoZero| + M) * |airyZero 1| / kappaComb) := by
    unfold jet
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlam]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hlam
    rw [norm_div, norm_mul, hu, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hk]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hgb (abs_nonneg _)) hk.le)
  have hnorm : |(A u).re - 1| ≤ ‖A u - 1‖ := by
    simpa only [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm (A u - 1)
  have hrem : ‖A u - 1 - jet‖ ≤
      M * (lam c * (1 + |airyZero 1| ^ 2) + c⁻¹ * Real.log c) := by
    rw [hu] at hJ
    exact hJ.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hlamsq (by positivity)) hcil) hM)
  refine hnorm.trans ?_
  rw [← sub_add_cancel (A u - 1) jet]
  refine (norm_add_le _ _).trans ((add_le_add hrem hJet).trans ?_)
  have hcoef : 0 ≤ |cSmTip| + (|g1GeoZero| + M) * |airyZero 1| / kappaComb := by positivity
  have hz : 0 ≤ c⁻¹ * Real.log c := mul_nonneg hci ((by norm_num : (0 : ℝ) ≤ 1).trans hlog)
  have hm := mul_nonneg hcoef hz
  have hs := mul_nonneg (mul_nonneg hM (sq_nonneg |airyZero 1|)) hz
  have ht := mul_nonneg hM hlam
  have htz := mul_nonneg hM hz
  nlinarith only [hm, hs, ht, htz]

/-- All constants in the comb quadrature error can be fixed before the
detuning range (D). -/
theorem window_comb_error_budget (P : CutoffParams) {rs C Cvi M Cf B : ℝ}
    (hrs : 0 < rs) (hC : 0 ≤ C) (hCvi : 0 ≤ Cvi) (hM : 0 ≤ M) (hCf : 0 ≤ Cf) (hB : 0 ≤ B) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ D : ℝ, 0 < D → ∀ᶠ c : ℝ in atTop,
      ∀ {d L Δ : ℝ}, 2 ≤ Nsplit P c → P.ν0 * c / 2 ≤ (Nsplit P c : ℝ) →
      (Nsplit P c : ℝ) ≤ P.ν0 * c →
      kappaComb * rs / (8 * lam c) ≤ L →
      Δ ≤ B * (lam c + c⁻¹ * Real.log c) →
      |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c →
      let N := Nsplit P c
      let K := M * (C + Cf)
      C * M * (N : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * N) +
        4 * K * (N : ℝ) ^ (-(4 / 3) : ℝ) + K * L ^ (-2 : ℝ) +
        M * ((C + 2 * Cvi) * |d| * (lam c + c⁻¹ * Real.log c) + 2 * C * c ^ (-(7 / 3) : ℝ)) +
        Δ * |d| ≤ Q * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
  let KN := (P.ν0 / 2) ^ (-(4 / 3) : ℝ)
  let KC := 1 + |Real.log (2 * P.ν0)|
  let KL := (kappaComb * rs / 8) ^ (-2 : ℝ) * kTip ^ (-(4 / 3) : ℝ)
  let K := M * (C + Cf)
  have hk := kappaComb_pos
  have hν := P.ν0_pos
  have hkt := kTip_pos
  have hKN : 0 ≤ KN := by dsimp only [KN]; positivity
  have hKC : 0 ≤ KC := by dsimp only [KC]; positivity
  have hKL : 0 ≤ KL := by dsimp only [KL]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨C * M * KN * KC + 4 * K * KN + K * KL + M * (C + 2 * Cvi + 2 * C) + B, by positivity, ?_⟩
  intro D hD
  obtain ⟨c1, _, hc1⟩ := UpperE1.lam_le_of_large (ε := 1 / (2 * D)) (by positivity)
  obtain ⟨c2, _, hc2⟩ := eps_le_of_large (ε := 1 / (2 * D)) (by positivity)
  filter_upwards [eventually_ge_atTop c1, eventually_ge_atTop c2, eventually_ge_atTop (3 : ℝ)]
    with c hc1' hc2' hc d L Δ hN hNlo hNhi hL hΔ hd
  let N := Nsplit P c
  let p := c ^ (-(4 / 3) : ℝ)
  let E := p * Real.log c
  let q := lam c + c⁻¹ * Real.log c
  have hc0 : 0 < c := by linarith only [hc]
  have hc1r : 1 ≤ c := by linarith only [hc]
  have hp : 0 ≤ p := Real.rpow_nonneg hc0.le _
  have hlog := one_le_log_three hc
  have hlog0 : 0 ≤ Real.log c := (by norm_num : (0 : ℝ) ≤ 1).trans hlog
  have hE : 0 ≤ E := mul_nonneg hp hlog0
  have hEp : p ≤ E := le_mul_of_one_le_right hp hlog
  have hlam0 := UpperE8.lam_pos' hc0
  have hq0 : 0 ≤ q := by dsimp only [q]; positivity
  have hq : q ≤ 1 / D := by
    dsimp only [q]
    have hnum : (1 : ℝ) / (2 * D) + 1 / (2 * D) = 1 / D := by ring
    exact (add_le_add (hc1 c hc1') (hc2 c hc2')).trans_eq hnum
  have hd' : |d| ≤ D * E := by simpa only [E, p, mul_assoc] using hd
  have hdq : |d| * q ≤ E := by
    calc
      _ ≤ (D * E) * (1 / D) := mul_le_mul hd' hq hq0 (by positivity)
      _ = _ := by field_simp
  have hlogN : Real.log (2 * (N : ℝ)) ≤ KC * Real.log c := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hl := Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hNhi (by norm_num : (0 : ℝ) ≤ 2))
    rw [show 2 * (P.ν0 * c) = (2 * P.ν0) * c by ring, Real.log_mul (by positivity) hc0.ne'] at hl
    have hm := le_mul_of_one_le_right (abs_nonneg (Real.log (2 * P.ν0))) hlog
    dsimp only [KC]
    nlinarith only [hl, hm, le_abs_self (Real.log (2 * P.ν0))]
  have hlogN0 : 0 ≤ Real.log (2 * (N : ℝ)) := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact Real.log_nonneg (by linarith only [this])
  have hNp : (N : ℝ) ^ (-(4 / 3) : ℝ) ≤ KN * p := N_rpow_le hν hc0 hNlo
  have hLp : L ^ (-2 : ℝ) ≤ KL * p := by
    let a := kappaComb * rs / 8
    have ha : 0 < a := by dsimp only [a]; positivity
    have hL' : a / lam c ≤ L := by
      dsimp only [a]
      convert hL using 1
      ring
    refine (Real.rpow_le_rpow_of_nonpos (div_pos ha hlam0) hL' (by norm_num)).trans_eq ?_
    rw [Real.div_rpow ha.le hlam0.le, Real.rpow_neg hlam0.le, div_inv_eq_mul]
    have he : lam c ^ (2 : ℝ) = kTip ^ (-(4 / 3) : ℝ) * p := by
      change ((kTip * c) ^ (-(2 / 3) : ℝ)) ^ (2 : ℝ) = _
      rw [← Real.rpow_mul (by positivity), show (-(2 / 3 : ℝ)) * 2 = -(4 / 3) by norm_num,
        Real.mul_rpow hkt.le hc0.le]
    rw [he]
    dsimp only [KL, a]
    ring
  have hR : c ^ (-(7 / 3) : ℝ) ≤ E :=
    (Real.rpow_le_rpow_of_exponent_le hc1r (by norm_num)).trans hEp
  have hfirst : C * M * (N : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * (N : ℝ)) ≤ C * M * KN * KC * E := by
    calc
      _ ≤ (C * M * (KN * p)) * (KC * Real.log c) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hNp (mul_nonneg hC hM)) hlogN hlogN0 (by positivity)
      _ = _ := by dsimp only [E]; ring
  have hsecond : 4 * K * (N : ℝ) ^ (-(4 / 3) : ℝ) ≤ 4 * K * KN * E := by
    calc
      _ ≤ 4 * K * (KN * E) :=
        mul_le_mul_of_nonneg_left (hNp.trans (mul_le_mul_of_nonneg_left hEp hKN)) (by positivity)
      _ = _ := by ring
  have hthird : K * L ^ (-2 : ℝ) ≤ K * KL * E :=
    (mul_le_mul_of_nonneg_left (hLp.trans (mul_le_mul_of_nonneg_left hEp hKL)) hK).trans_eq (by ring)
  have hfourth : M * ((C + 2 * Cvi) * |d| * q + 2 * C * c ^ (-(7 / 3 : ℝ))) ≤
      M * (C + 2 * Cvi + 2 * C) * E := by
    rw [mul_assoc (C + 2 * Cvi) |d| q]
    exact (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hdq (by positivity)) (mul_le_mul_of_nonneg_left hR (by positivity))) hM).trans_eq (by ring)
  have hfifth : Δ * |d| ≤ B * E := by
    calc
      _ ≤ (B * q) * |d| := mul_le_mul_of_nonneg_right hΔ (abs_nonneg _)
      _ = B * (|d| * q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdq hB
  change C * M * (N : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * (N : ℝ)) +
    4 * K * (N : ℝ) ^ (-(4 / 3) : ℝ) + K * L ^ (-2 : ℝ) +
    M * ((C + 2 * Cvi) * |d| * q + 2 * C * c ^ (-(7 / 3) : ℝ)) + Δ * |d| ≤ _
  exact (add_le_add (add_le_add (add_le_add (add_le_add hfirst hsecond) hthird) hfourth) hfifth).trans_eq (by
    change _ = _ * E
    ring)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowRate.first_sample_amplitude_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_sample_amplitude_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowRate.window_comb_error_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_comb_error_budget

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowRate
