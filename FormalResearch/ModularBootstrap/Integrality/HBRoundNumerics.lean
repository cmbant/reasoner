module

public import FormalResearch.ModularBootstrap.Integrality.HBRoundAnalysis

/-!
# Quantitative estimates for the wide-cell repair (`int:hb-integer`)

`integrality.tex`, Theorem INT-3HB (`int:hb-integer`), proof.  With `r = c^{1/3}`, the moment order
`M = ⌈K c⌉`, the wide cell `[T, B_w]`, `B_w = T + c + 1`, the reserve `δ ρ`,
`δ = κ c^{-1/3} η`, `η = exp(-L c + C₀ r²)`, this file proves the three inequalities
`hK`, `hpos`, `htail` of `hb_round_measure` and the first-shell inequality of `shell_floor`,
for `r` large, from the Hermite--Biehler offsets of the sites (`T - B₀ ≤ E r`, `B₀ ≥ ξ̄ c - E r`).

All statements are **proved**.
-/

@[expose] public section

open Real Filter Topology Set

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.ModularBootstrap

/-- The sup bound of the cell kernel (`abs_cellKernel_le`) with `u - z` replaced by `d`. -/
noncomputable def hbCellBound (M : ℕ) (u v d : ℝ) : ℝ :=
  2 / (v - u) * (2 / π * (((M : ℝ) + 1) ^ 2 * Real.exp ((M : ℝ) * (2 * √(2 * d / (v - u))))))

/-- The absolute moment-order constant `K` of the wide-cell construction (`int:hb-integer`). -/
noncomputable def hbRoundK : ℝ := max 2000 (3 * sonineRepairConst + 3)

/-- The exponent constant `C₂ = 2 √(2E) (K + 1)` of the cell kernel bound. -/
noncomputable def hbRoundC2 (E : ℝ) : ℝ := 2 * √(2 * E) * (hbRoundK + 1)

lemma two_thousand_le_hbRoundK : 2000 ≤ hbRoundK := le_max_left _ _

lemma three_sonine_add_three_le_hbRoundK : 3 * sonineRepairConst + 3 ≤ hbRoundK := le_max_right _ _

/-- The cell kernel bound is monotone in the distance. -/
lemma hbCellBound_mono (M : ℕ) {u v d d' : ℝ} (huv : u < v) (hd : d ≤ d') :
    hbCellBound M u v d ≤ hbCellBound M u v d' := by
  unfold hbCellBound
  have hvu : 0 < v - u := sub_pos.2 huv
  have h1 : √(2 * d / (v - u)) ≤ √(2 * d' / (v - u)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hvu.le)
  have h2 : Real.exp ((M : ℝ) * (2 * √(2 * d / (v - u)))) ≤
      Real.exp ((M : ℝ) * (2 * √(2 * d' / (v - u)))) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg M))
  have hpi := Real.pi_pos
  gcongr

/-- `|cellKernel|` at a site `x ∈ [B₀, T)` is at most `hbCellBound M T B_w (T - B₀)`. -/
lemma abs_cellKernel_le_hbCellBound (M : ℕ) {B0 T Bw x t : ℝ} (hTB : T < Bw) (hx : B0 ≤ x)
    (hxT : x < T) (ht : t ∈ Icc T Bw) :
    |cellKernel M T Bw x t| ≤ hbCellBound M T Bw (T - B0) :=
  (abs_cellKernel_le M hTB hxT ht).trans (hbCellBound_mono M hTB (by linarith))

/-- **Size of the cell kernel**: for `c = r³`, `M ≤ K c + 1`, `0 ≤ d ≤ E r`,
`hbCellBound M T (T + c + 1) d ≤ ((K+2) c)² exp(C₂ r²)`. -/
lemma hbCellBound_le {E r T d : ℝ} {M : ℕ} (hE : 0 ≤ E) (hr : 1 ≤ r)
    (hM : (M : ℝ) ≤ hbRoundK * r ^ 3 + 1) (hd : d ≤ E * r) :
    hbCellBound M T (T + r ^ 3 + 1) d ≤ ((hbRoundK + 2) * r ^ 3) ^ 2 * Real.exp (hbRoundC2 E * r ^ 2) := by
  have hK := two_thousand_le_hbRoundK
  have hpi := Real.pi_gt_three
  have hr0 : 0 < r := by linarith
  have hr3 : 1 ≤ r ^ 3 := one_le_pow₀ hr
  have hs : T + r ^ 3 + 1 - T = r ^ 3 + 1 := by ring
  unfold hbCellBound
  rw [hs]
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  -- the prefactor
  have h1 : 2 / (r ^ 3 + 1) * (2 / π) ≤ 1 := by
    have e1 : 2 / (r ^ 3 + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have e2 : 2 / π ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    calc 2 / (r ^ 3 + 1) * (2 / π) ≤ 1 * 1 := mul_le_mul e1 e2 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  -- the square
  have h2 : ((M : ℝ) + 1) ^ 2 ≤ ((hbRoundK + 2) * r ^ 3) ^ 2 := by
    have : (M : ℝ) + 1 ≤ (hbRoundK + 2) * r ^ 3 := by nlinarith
    exact pow_le_pow_left₀ (by positivity) this 2
  -- the exponent
  have h3 : √(2 * d / (r ^ 3 + 1)) ≤ √(2 * E) / r := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 2 * d * r ^ 2 ≤ 2 * E * r ^ 3 := by nlinarith [mul_le_mul_of_nonneg_right hd (sq_nonneg r)]
    nlinarith
  have h4 : (M : ℝ) * (2 * √(2 * d / (r ^ 3 + 1))) ≤ hbRoundC2 E * r ^ 2 := by
    have h5 : (M : ℝ) * (2 * √(2 * d / (r ^ 3 + 1))) ≤ (hbRoundK * r ^ 3 + 1) * (2 * (√(2 * E) / r)) :=
      mul_le_mul hM (by linarith) (by positivity) (by positivity)
    refine h5.trans ?_
    unfold hbRoundC2
    have hsq : 0 ≤ √(2 * E) := Real.sqrt_nonneg _
    have : (hbRoundK * r ^ 3 + 1) * (2 * (√(2 * E) / r)) = 2 * √(2 * E) * (hbRoundK * r ^ 2 + 1 / r) := by
      field_simp
    rw [this]
    have h6 : 1 / r ≤ r ^ 2 := by
      rw [div_le_iff₀ hr0]; nlinarith [one_le_pow₀ (n := 2) hr]
    have : hbRoundK * r ^ 2 + 1 / r ≤ (hbRoundK + 1) * r ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * √(2 * E))]
  calc 2 / (r ^ 3 + 1) * (2 / π * (((M : ℝ) + 1) ^ 2 * Real.exp ((M : ℝ) * (2 * √(2 * d / (r ^ 3 + 1))))))
      = (2 / (r ^ 3 + 1) * (2 / π)) * (((M : ℝ) + 1) ^ 2 * Real.exp ((M : ℝ) * (2 * √(2 * d / (r ^ 3 + 1))))) := by ring
    _ ≤ 1 * (((hbRoundK + 2) * r ^ 3) ^ 2 * Real.exp (hbRoundC2 E * r ^ 2)) := by
        refine mul_le_mul h1 (mul_le_mul h2 (Real.exp_le_exp.2 h4) (Real.exp_pos _).le (by positivity)) (by positivity) zero_le_one
    _ = _ := one_mul _

lemma rpow_third_pow_three {r : ℝ} (hr : 0 ≤ r) : (r ^ 3) ^ ((1 : ℝ) / 3) = r := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr]; norm_num

/-- **Lower bound of the Cardy core at the gap `T`**: for `r` large, `T ≥ B₀ ≥ ξ̄ r³ - E r`,
`T ≤ ξ̄ r³ + E r`, `ρ_core(T) ≥ 15^{-(w-1)/2} r^{-6} exp(L r³ - D r)`. -/
theorem hb_round_core_lower (w : ℕ) {E : ℝ} (hE : 0 ≤ E) :
    ∃ D r₀ : ℝ, 0 ≤ D ∧ 4 ≤ r₀ ∧ ∀ {r B0 T : ℝ}, r₀ ≤ r → xiBar * r ^ 3 - E * r ≤ B0 → B0 ≤ T →
      T ≤ xiBar * r ^ 3 + E * r →
      (1 / 15 : ℝ) ^ (((w - 1 : ℕ) : ℝ) / 2) * (1 / r ^ 6) * Real.exp (intL * r ^ 3 - D * r) ≤
        rhoLowerCore w (r ^ 3 / 12) T := by
  obtain ⟨D, r₁, hD0, hr₁, hD⟩ := four_pi_sqrt_ge_hb hE
  have hξ1 := xiBar_ge
  have hξ2 := xiBar_lt
  refine ⟨D, max (max r₁ 4) (max (2 * E / xiBar + 1) (2 * E + 1)), hD0, ?_, ?_⟩
  · exact (le_max_right r₁ 4).trans (le_max_left _ _)
  intro r B0 T hr hB0lo hB0T hThi
  have hr₁r : r₁ ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hr4 : 4 ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have hrE : 2 * E / xiBar + 1 ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hrE2 : 2 * E + 1 ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
  have hr0 : 0 < r := by linarith
  have hξpos : 0 < xiBar := by linarith
  have hr3 : 0 < r ^ 3 := by positivity
  -- E r ≤ ξ̄ r³ / 2
  have hEr : E * r ≤ xiBar * r ^ 3 / 2 := by
    have h1 : 2 * E / xiBar ≤ r := by linarith
    have h2 : 2 * E ≤ xiBar * r := by rw [div_le_iff₀ hξpos] at h1; linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg r)]
  have hB0 : r ^ 3 / 180 ≤ B0 := by nlinarith
  have hT0 : r ^ 3 / 180 ≤ T := hB0.trans hB0T
  have hTle : T ≤ r ^ 3 := by
    have : E * r ≤ r ^ 3 / 2 := by nlinarith [mul_le_mul_of_nonneg_right (show E ≤ r / 2 by linarith) (sq_nonneg r)]
    nlinarith
  set a : ℝ := r ^ 3 / 12 with ha
  have ha0 : 0 < a := by positivity
  have hTa : 1 / 15 ≤ T / a := by
    rw [le_div_iff₀ ha0, ha]; nlinarith
  have hy1 : 1 ≤ a * T := by
    have : r ^ 6 ≥ 4096 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hr4 6]
    have h6 := mul_le_mul_of_nonneg_left hT0 ha0.le
    have h7 : a * (r ^ 3 / 180) = r ^ 6 / 2160 := by rw [ha]; ring
    linarith
  have hy2 : a * T ≤ r ^ 6 := by
    have h6 := mul_le_mul_of_nonneg_left hTle ha0.le
    have h7 : a * r ^ 3 = r ^ 6 / 12 := by rw [ha]; ring
    have : 0 < r ^ 6 := by positivity
    linarith
  have hcore : 1 / r ^ 6 ≤ (a * T) ^ (-(1 / 4 : ℝ)) := by
    have h1 : (a * T) ^ (-1 : ℝ) ≤ (a * T) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    refine le_trans ?_ h1
    exact one_div_le_one_div_of_le (by linarith) hy2 |>.trans_eq' rfl |> fun h => by
      simpa [one_div] using h
  have hexp : intL * r ^ 3 - D * r ≤ 4 * π * Real.sqrt (a * T) := by
    have := hD (c := r ^ 3) (T := T) hr3.le (by rw [rpow_third_pow_three hr0.le]; linarith)
      (by rw [rpow_third_pow_three hr0.le]; linarith)
    rw [rpow_third_pow_three hr0.le] at this
    exact this
  unfold rhoLowerCore
  have h1 : (1 / 15 : ℝ) ^ (((w - 1 : ℕ) : ℝ) / 2) ≤ (T / a) ^ (((w - 1 : ℕ) : ℝ) / 2) :=
    Real.rpow_le_rpow (by norm_num) hTa (by positivity)
  have h2 : Real.exp (intL * r ^ 3 - D * r) ≤ Real.exp (4 * π * Real.sqrt (a * T)) :=
    Real.exp_le_exp.2 hexp
  calc (1 / 15 : ℝ) ^ (((w - 1 : ℕ) : ℝ) / 2) * (1 / r ^ 6) * Real.exp (intL * r ^ 3 - D * r)
      ≤ (T / a) ^ (((w - 1 : ℕ) : ℝ) / 2) * (a * T) ^ (-(1 / 4 : ℝ)) *
          Real.exp (4 * π * Real.sqrt (a * T)) := by
        refine mul_le_mul (mul_le_mul h1 hcore (by positivity) (by positivity)) h2 (Real.exp_pos _).le
          (by positivity)

/-- info: 'FormalResearch.ModularBootstrap.Integrality.hb_round_core_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_round_core_lower

/-- The exponent constant `C₀ = C₂ + 1` of `η = exp(-L c + C₀ r²)`. -/
noncomputable def hbRoundC0 (E : ℝ) : ℝ := hbRoundC2 E + 1

/-- The reserve `δ = κ r⁻¹ exp(-L r³ + C₀ r²)` (`r = c^{1/3}`). -/
noncomputable def hbRoundDelta (κ E r : ℝ) : ℝ :=
  κ * r⁻¹ * Real.exp (-intL * r ^ 3 + hbRoundC0 E * r ^ 2)

/-- Polynomial prefactors times `exp(C₂ r²)` lie below `Q r⁻⁷ exp((C₂+1) r² - D r)`. -/
lemma eventually_poly_le_Psi {Q : ℝ} (hQ : 0 < Q) (A C2 D : ℝ) (n : ℕ) :
    ∀ᶠ r : ℝ in atTop,
      A * r ^ n * Real.exp (C2 * r ^ 2) ≤ Q * (1 / r ^ 7) * Real.exp ((C2 + 1) * r ^ 2 - D * r) := by
  filter_upwards [eventually_mul_pow_exp_le (A / Q) D (n + 7) 1 le_rfl, eventually_gt_atTop (0 : ℝ)]
    with r hr hr0
  simp only [pow_one] at hr
  have h1 : (A / Q) * r ^ (n + 7) * Real.exp (D * r) * Real.exp (C2 * r ^ 2) ≤
      Real.exp (r ^ 2) * Real.exp (C2 * r ^ 2) := by
    have := mul_le_mul_of_nonneg_right hr (Real.exp_pos (C2 * r ^ 2)).le
    simpa [pow_succ] using this
  have h2 : Real.exp (r ^ 2) * Real.exp (C2 * r ^ 2) = Real.exp ((C2 + 1) * r ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp ((C2 + 1) * r ^ 2 - D * r) * Real.exp (D * r) = Real.exp ((C2 + 1) * r ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpos : 0 < Real.exp (D * r) := Real.exp_pos _
  have h4 : A * r ^ n * Real.exp (C2 * r ^ 2) * (r ^ 7 * Real.exp (D * r)) ≤
      Q * (1 / r ^ 7) * Real.exp ((C2 + 1) * r ^ 2 - D * r) * (r ^ 7 * Real.exp (D * r)) := by
    have e1 : Q * (1 / r ^ 7) * Real.exp ((C2 + 1) * r ^ 2 - D * r) * (r ^ 7 * Real.exp (D * r)) =
        Q * Real.exp ((C2 + 1) * r ^ 2) := by
      rw [← h3]; field_simp
    rw [e1]
    have e2 : A * r ^ n * Real.exp (C2 * r ^ 2) * (r ^ 7 * Real.exp (D * r)) =
        Q * ((A / Q) * r ^ (n + 7) * Real.exp (D * r) * Real.exp (C2 * r ^ 2)) := by
      field_simp
      ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left (h1.trans_eq h2) hQ.le
  exact le_of_mul_le_mul_right h4 (by positivity)

/-- The reserve times the Cardy core lower bound: `(δ/2) cv [15^{-e} r⁻⁶ e^{L r³ - D r}]
  = Q r⁻⁷ e^{C₀ r² - D r}` with `Q = κ cv 15^{-e} / 2`. -/
lemma reserve_core_eq (w : ℕ) {cv κ E D r : ℝ} (hr : 0 < r) :
    hbRoundDelta κ E r / 2 * (cv * ((1 / 15 : ℝ) ^ (((w - 1 : ℕ) : ℝ) / 2) * (1 / r ^ 6) *
        Real.exp (intL * r ^ 3 - D * r))) =
      (κ * cv * (1 / 15 : ℝ) ^ (((w - 1 : ℕ) : ℝ) / 2) / 2) * (1 / r ^ 7) *
        Real.exp ((hbRoundC2 E + 1) * r ^ 2 - D * r) := by
  unfold hbRoundDelta hbRoundC0
  have : Real.exp (-intL * r ^ 3 + (hbRoundC2 E + 1) * r ^ 2) * Real.exp (intL * r ^ 3 - D * r) =
      Real.exp ((hbRoundC2 E + 1) * r ^ 2 - D * r) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← this]
  field_simp

/-- **`hpos`**: the defect density of the wide cell is at most `(δ/2) ρ`. -/
theorem hb_round_hpos (w : ℕ) (ns : ℕ) {cv κ : ℝ} (hcv : 0 < cv) (hκ : 0 < κ) {E : ℝ} (hE : 0 ≤ E) :
    ∃ r₀ : ℝ, 4 ≤ r₀ ∧ ∀ {r B0 T : ℝ} {M : ℕ}, r₀ ≤ r → xiBar * r ^ 3 - E * r ≤ B0 → B0 ≤ T →
      T - B0 ≤ E * r → T ≤ xiBar * r ^ 3 + E * r → (M : ℝ) ≤ hbRoundK * r ^ 3 + 1 →
      (ns : ℝ) * hbCellBound M T (T + r ^ 3 + 1) (T - B0) ≤
        hbRoundDelta κ E r / 2 * (cv * rhoLowerCore w (r ^ 3 / 12) T) := by
  obtain ⟨D, r₁, hD0, hr₁, hcore⟩ := hb_round_core_lower w hE
  have hQ : 0 < κ * cv * (1 / 15 : ℝ) ^ (((w - 1 : ℕ) : ℝ) / 2) / 2 := by positivity
  obtain ⟨r₂, hr₂⟩ := eventually_atTop.1
    (eventually_poly_le_Psi hQ ((ns : ℝ) * (hbRoundK + 2) ^ 2) (hbRoundC2 E) D 6)
  refine ⟨max r₁ (max r₂ 1), hr₁.trans (le_max_left _ _), fun {r B0 T M} hr hB0lo hB0T hTB0 hThi hM => ?_⟩
  have hr₁r : r₁ ≤ r := (le_max_left _ _).trans hr
  have hr₂r : r₂ ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hr1 : 1 ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
  have hr0 : 0 < r := by linarith
  have hcl := hcore hr₁r hB0lo hB0T hThi
  have h1 : (ns : ℝ) * hbCellBound M T (T + r ^ 3 + 1) (T - B0) ≤
      (ns : ℝ) * (((hbRoundK + 2) * r ^ 3) ^ 2 * Real.exp (hbRoundC2 E * r ^ 2)) :=
    mul_le_mul_of_nonneg_left (hbCellBound_le hE hr1 hM hTB0) (Nat.cast_nonneg _)
  have h2 := hr₂ r hr₂r
  have h3 : (ns : ℝ) * (((hbRoundK + 2) * r ^ 3) ^ 2 * Real.exp (hbRoundC2 E * r ^ 2)) =
      ((ns : ℝ) * (hbRoundK + 2) ^ 2) * r ^ 6 * Real.exp (hbRoundC2 E * r ^ 2) := by ring
  rw [h3] at h1
  refine h1.trans (h2.trans ?_)
  rw [← reserve_core_eq w (cv := cv) (κ := κ) (E := E) (D := D) hr0]
  have hδ0 : 0 ≤ hbRoundDelta κ E r / 2 := by
    unfold hbRoundDelta; positivity
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcl hcv.le) hδ0

/-- info: 'FormalResearch.ModularBootstrap.Integrality.hb_round_hpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_round_hpos

end FormalResearch.ModularBootstrap.Integrality
