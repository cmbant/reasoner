module

public import FormalResearch.ModularBootstrap.Integrality.HBRoundTail

/-!
# Quantitative estimates for the wide-cell repair, first shell (`int:hb-integer`)

`integrality.tex`, Theorem INT-3HB (`int:hb-integer`): the first-shell inequality of `shell_floor` at the
reserve `Δ = δ/2` (`hb_round_shell`), for `r` large.  Continuation of `HBRoundTail`.

All statements are **proved**.
-/

@[expose] public section

open Real Filter Topology Set

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.ModularBootstrap

lemma hbRoundC2_nonneg (E : ℝ) : 0 ≤ hbRoundC2 E := by
  unfold hbRoundC2; have := two_thousand_le_hbRoundK; positivity

/-- The reserve `Δ = δ/2` is in `(0, 1]` and `0 ≤ log(1/Δ) ≤ 2 r³` for large `r`. -/
lemma hb_delta_facts {κ : ℝ} (hκ : 0 < κ) (E : ℝ) :
    ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ {r : ℝ}, r₀ ≤ r →
      0 < hbRoundDelta κ E r / 2 ∧ hbRoundDelta κ E r / 2 ≤ 1 ∧
      0 ≤ Real.log (1 / (hbRoundDelta κ E r / 2)) ∧
      Real.log (1 / (hbRoundDelta κ E r / 2)) ≤ 2 * r ^ 3 := by
  have hL := intL_pos
  have hC2 := hbRoundC2_nonneg E
  have hC0 : 0 ≤ hbRoundC0 E := by unfold hbRoundC0; linarith
  refine ⟨max (2 / κ + 1) (hbRoundC0 E / intL + κ / 2 + 1), ?_, ?_⟩
  · have : 0 ≤ 2 / κ := by positivity
    exact (by linarith : (1 : ℝ) ≤ 2 / κ + 1).trans (le_max_left _ _)
  intro r hr
  have hrκ : 2 / κ + 1 ≤ r := (le_max_left _ _).trans hr
  have hrC : hbRoundC0 E / intL + κ / 2 + 1 ≤ r := (le_max_right _ _).trans hr
  have h2κ : 0 ≤ 2 / κ := by positivity
  have hr0 : 0 < r := by linarith
  have hr3p : 0 < r ^ 3 := by positivity
  have hδpos : 0 < hbRoundDelta κ E r := by unfold hbRoundDelta; positivity
  have hΔ0 : 0 < hbRoundDelta κ E r / 2 := by positivity
  have hΔ1 : hbRoundDelta κ E r / 2 ≤ 1 := by
    have h1 : Real.exp (-intL * r ^ 3 + hbRoundC0 E * r ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have h2 : hbRoundC0 E / intL ≤ r := by
        have := div_nonneg hC0 hL.le; linarith
      rw [div_le_iff₀ hL] at h2
      nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg r)]
    have h3 : κ * r⁻¹ ≤ 2 := by
      have := div_nonneg hC0 hL.le
      rw [← div_eq_mul_inv, div_le_iff₀ hr0]; linarith
    calc hbRoundDelta κ E r / 2 = (κ * r⁻¹ * Real.exp (-intL * r ^ 3 + hbRoundC0 E * r ^ 2)) / 2 := rfl
      _ ≤ (2 * 1) / 2 := by gcongr
      _ = 1 := by norm_num
  have hlog0 : 0 ≤ Real.log (1 / (hbRoundDelta κ E r / 2)) :=
    Real.log_nonneg (by rw [le_div_iff₀ hΔ0]; linarith)
  refine ⟨hΔ0, hΔ1, hlog0, ?_⟩
  have h1 : 1 / (hbRoundDelta κ E r / 2) = (2 * r / κ) * Real.exp (intL * r ^ 3 - hbRoundC0 E * r ^ 2) := by
    unfold hbRoundDelta
    have : Real.exp (-intL * r ^ 3 + hbRoundC0 E * r ^ 2) * Real.exp (intL * r ^ 3 - hbRoundC0 E * r ^ 2) = 1 := by
      rw [← Real.exp_add]; simp
    field_simp
    rw [← this]; ring_nf
  rw [h1, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have h2 : Real.log (2 * r / κ) ≤ 2 * r / κ := by
    have := Real.log_le_sub_one_of_pos (show 0 < 2 * r / κ by positivity)
    linarith
  have h3 : 2 * r / κ ≤ r ^ 3 := by
    have h4 : 2 / κ ≤ r := by linarith
    have h5 : 2 * r / κ = (2 / κ) * r := by ring
    rw [h5]
    have : (2 / κ) * r ≤ r * r := mul_le_mul_of_nonneg_right h4 hr0.le
    nlinarith [sq_nonneg r, mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ r by linarith) hr0.le]
  have h5 : intL * r ^ 3 ≤ r ^ 3 := by
    have := mul_le_mul_of_nonneg_right intL_le_one hr3p.le
    linarith
  have h6 : 0 ≤ hbRoundC0 E * r ^ 2 := by positivity
  linarith

lemma pow_six_ge {r : ℝ} (hr : 125 ≤ r ^ 3) : 15625 ≤ r ^ 6 := by
  have : r ^ 6 = (r ^ 3) ^ 2 := by ring
  rw [this]; nlinarith

/-- **First-shell inequality and side conditions** for the shell construction started at `T` with the
reserve `Δ = δ/2` (`shell_floor`, `int_atom_lam`). -/
theorem hb_round_shell (w : ℕ) {cv κ E K' : ℝ} (hcv : 0 < cv) (hκ : 0 < κ) (hE : 0 ≤ E)
    (hK' : 0 ≤ K') :
    ∃ r₀ : ℝ, 4 ≤ r₀ ∧ ∀ {r B0 T : ℝ}, r₀ ≤ r → xiBar * r ^ 3 - E * r ≤ B0 → B0 ≤ T →
      T ≤ xiBar * r ^ 3 + E * r →
      (0 < hbRoundDelta κ E r / 2 ∧ hbRoundDelta κ E r / 2 ≤ 1) ∧ r ^ 3 / 96 ≤ T ∧
      9 / 2 ≤ 4 * π * √(r ^ 3 / 12 * T) ∧ 0 < Real.log (r ^ 3 / 12 * T) ∧
      5120 * (K' + 3) ^ 2 * (r ^ 3 / 12 + T + 2 + Real.log (1 / (hbRoundDelta κ E r / 2)) + w) ^ 2 ≤
        hbRoundDelta κ E r / 2 * cv * rhoLowerCore w (r ^ 3 / 12) T *
          (Real.log (r ^ 3 / 12 * T)) ^ 2 := by
  obtain ⟨D, r₁, hD0, hr₁, hcore⟩ := hb_round_core_lower w hE
  obtain ⟨rg, hrg4, hgeom⟩ := hb_geom hE
  obtain ⟨rd, hrd1, hdelta⟩ := hb_delta_facts hκ E
  have hQ : 0 < κ * cv * (1 / 15 : ℝ) ^ (((w - 1 : ℕ) : ℝ) / 2) / 2 := by positivity
  obtain ⟨r₂, hr₂⟩ := eventually_atTop.1
    (eventually_poly_le_Psi hQ (81920 * (K' + 3) ^ 2) (hbRoundC2 E) D 6)
  refine ⟨max (max r₁ rg) (max (max r₂ 5) (max rd (2 * (w + 2 : ℝ)))),
    hr₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro r B0 T hr hB0lo hB0T hThi
  have hr₁r : r₁ ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hrg : rg ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have hr₂r : r₂ ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hr))
  have hr5 : 5 ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hr))
  have hrW : max rd (2 * (w + 2 : ℝ)) ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
  have hrd : rd ≤ r := (le_max_left _ _).trans hrW
  have hrw : 2 * (w + 2 : ℝ) ≤ r := (le_max_right _ _).trans hrW
  have hr0 : 0 < r := by linarith
  have hr3p : 0 < r ^ 3 := by positivity
  obtain ⟨hB96, -, hTr3, -, -⟩ := hgeom hrg hB0lo hB0T hThi
  have hT96 : r ^ 3 / 96 ≤ T := hB96.trans hB0T
  have hTpos : 0 < T := by linarith
  have hr3_5 : 125 ≤ r ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hr5 3]
  obtain ⟨hΔ0, hΔ1, hlog0, hlog⟩ := hdelta hrd
  set Δ := hbRoundDelta κ E r / 2 with hΔ
  -- the sum
  have hS : r ^ 3 / 12 + T + 2 + Real.log (1 / Δ) + w ≤ 4 * r ^ 3 := by
    have h1 : (2 : ℝ) + w ≤ r ^ 3 / 2 := by
      have : (2 : ℝ) + w ≤ r / 2 := by linarith
      have : r ≤ r ^ 3 := by nlinarith [sq_nonneg r]
      linarith
    linarith
  have hS0 : 0 ≤ r ^ 3 / 12 + T + 2 + Real.log (1 / Δ) + w := by positivity
  have hS2 : (r ^ 3 / 12 + T + 2 + Real.log (1 / Δ) + w) ^ 2 ≤ 16 * r ^ 6 := by
    have := pow_le_pow_left₀ hS0 hS 2
    calc _ ≤ (4 * r ^ 3) ^ 2 := this
      _ = 16 * r ^ 6 := by ring
  -- the logarithm of `a T`
  have haT : r ^ 6 / 1152 ≤ r ^ 3 / 12 * T := by
    have := mul_le_mul_of_nonneg_left hT96 (by positivity : (0 : ℝ) ≤ r ^ 3 / 12)
    have e : r ^ 3 / 12 * (r ^ 3 / 96) = r ^ 6 / 1152 := by ring
    linarith
  have haT1 : 3 ≤ r ^ 3 / 12 * T := by
    have := pow_six_ge hr3_5
    linarith
  have hlogaT : 1 ≤ Real.log (r ^ 3 / 12 * T) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have h9 : 9 / 2 ≤ 4 * π * √(r ^ 3 / 12 * T) := by
    have h1 : r ^ 3 / 35 ≤ √(r ^ 3 / 12 * T) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have := pow_six_ge hr3_5
      nlinarith [sq_nonneg (r ^ 3)]
    have := Real.pi_gt_three
    have h2 : 4 * π * (r ^ 3 / 35) ≤ 4 * π * √(r ^ 3 / 12 * T) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  refine ⟨⟨hΔ0, hΔ1⟩, hT96, h9, by linarith, ?_⟩
  have hcl := hcore hr₁r hB0lo hB0T hThi
  have hlog2 : 1 ≤ (Real.log (r ^ 3 / 12 * T)) ^ 2 := one_le_pow₀ hlogaT
  have hP := hr₂ r hr₂r
  have hexp1 : 1 ≤ Real.exp (hbRoundC2 E * r ^ 2) := by
    rw [Real.one_le_exp_iff]; have := hbRoundC2_nonneg E; positivity
  have hA : (81920 * (K' + 3) ^ 2) * r ^ 6 ≤
      (81920 * (K' + 3) ^ 2) * r ^ 6 * Real.exp (hbRoundC2 E * r ^ 2) := by
    have : 0 ≤ (81920 * (K' + 3) ^ 2) * r ^ 6 := by positivity
    simpa using mul_le_mul_of_nonneg_left hexp1 this
  have hres := reserve_core_eq w (cv := cv) (κ := κ) (E := E) (D := D) hr0
  have hcl' : Δ * (cv * ((1 / 15 : ℝ) ^ (((w - 1 : ℕ) : ℝ) / 2) * (1 / r ^ 6) *
        Real.exp (intL * r ^ 3 - D * r))) ≤ Δ * (cv * rhoLowerCore w (r ^ 3 / 12) T) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcl hcv.le) hΔ0.le
  have hρ0 : 0 ≤ rhoLowerCore w (r ^ 3 / 12) T := (rhoLowerCore_pos (by positivity) hTpos).le
  calc 5120 * (K' + 3) ^ 2 * (r ^ 3 / 12 + T + 2 + Real.log (1 / Δ) + w) ^ 2
      ≤ 5120 * (K' + 3) ^ 2 * (16 * r ^ 6) := by gcongr
    _ = (81920 * (K' + 3) ^ 2) * r ^ 6 := by ring
    _ ≤ (81920 * (K' + 3) ^ 2) * r ^ 6 * Real.exp (hbRoundC2 E * r ^ 2) := hA
    _ ≤ (κ * cv * (1 / 15 : ℝ) ^ (((w - 1 : ℕ) : ℝ) / 2) / 2) * (1 / r ^ 7) *
          Real.exp ((hbRoundC2 E + 1) * r ^ 2 - D * r) := hP
    _ = Δ * (cv * ((1 / 15 : ℝ) ^ (((w - 1 : ℕ) : ℝ) / 2) * (1 / r ^ 6) *
          Real.exp (intL * r ^ 3 - D * r))) := by rw [← hres]
    _ ≤ Δ * (cv * rhoLowerCore w (r ^ 3 / 12) T) := hcl'
    _ = Δ * cv * rhoLowerCore w (r ^ 3 / 12) T * 1 := by ring
    _ ≤ Δ * cv * rhoLowerCore w (r ^ 3 / 12) T * (Real.log (r ^ 3 / 12 * T)) ^ 2 :=
        mul_le_mul_of_nonneg_left hlog2 (by positivity)

/-- info: 'FormalResearch.ModularBootstrap.Integrality.hb_round_shell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_round_shell

end FormalResearch.ModularBootstrap.Integrality
