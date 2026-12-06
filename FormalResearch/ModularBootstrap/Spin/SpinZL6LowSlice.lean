module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL6LowE
public import FormalResearch.ModularBootstrap.Spin.SpinZL4BoxSlice
public import FormalResearch.ModularBootstrap.Spin.SpinZL6ScaledFull
public import FormalResearch.ModularBootstrap.Spin.SpinZEqL18
public import FormalResearch.ModularBootstrap.Spin.SpinZL4TipNeg
public import FormalResearch.ModularBootstrap.Spin.SpinZH8Shift
public import FormalResearch.ModularBootstrap.Spin.SpinZL6CircleGen

/-!
# SPIN-Z Part L (L.6, low energies): the slice bound from the box, scaled-tip and deficit cases

`L6LowSlice K1` (`SpinZL6LowE`) is the pointwise `(6K,3K)` bound for `H_n` on the low slices.
Here:
* `l6_slice_tip_eq`: on every slice, `|H_n(sliceMap J E)| · exp(W) = ‖tipRow a Φ N μ j Δ (btOf (E/a) Δ)‖`
  with `Δ = j/(2a)`, `j = |J|`, `W` the density exponent of `nuTildeDens_le_exp`. So the tip bounds
  apply pointwise, with no window, when `κ' = E/a`.
* `kappaStar_gt_three_tenths`: `3/10 < κ_*`, so `[κ_* − 10⁻⁴, κ_*] ⊆ [kLo, κ_*]`.
-/

@[expose] public section

open scoped Real ENNReal
open MeasureTheory Set Filter

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-- `3/10 < κ_*`, from `arsinh 1 > 0.88` and `π < 3.15` (`κ_* = 4 (arsinh 1 / π)²`). -/
lemma kappaStar_gt_three_tenths : (3 / 10 : ℝ) < kappaStar := by
  have h1 : (0.88 : ℝ) < Real.arsinh 1 := arsinh_one_gt_088
  have hpi : π < 3.15 := Real.pi_lt_d2
  have hpos : 0 < π := Real.pi_pos
  have hξ : (0.88 : ℝ) / 3.15 ≤ Real.arsinh 1 / π := by
    rw [div_le_div_iff₀ (by norm_num) hpos]
    linarith
  unfold kappaStar xiStar
  have hsq : ((0.88 : ℝ) / 3.15) ^ 2 ≤ (Real.arsinh 1 / π) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hξ 2
  nlinarith

/-- The exponent of `nuTildeDens_le_exp` in the `(m, |J|)` form of `l6_weight_identity`. -/
lemma l6_exp_sym {a E J : ℝ} (_hEJ : |J| < E) :
    2 * π * Real.sqrt (2 * a * ((E + J) / 2)) + 2 * π * Real.sqrt (2 * a * ((E - J) / 2)) =
      2 * π * (Real.sqrt (2 * a * ((E - |J|) / 2 + |J|)) + Real.sqrt (2 * a * ((E - |J|) / 2))) := by
  rcases abs_cases J with ⟨habs, _⟩ | ⟨habs, _⟩
  · rw [habs]
    have e1 : (E - J) / 2 + J = (E + J) / 2 := by ring
    rw [e1]; ring
  · rw [habs]
    have e1 : (E - -J) / 2 + -J = (E - J) / 2 := by ring
    have e2 : (E - -J) / 2 = (E + J) / 2 := by ring
    rw [e1, e2]; ring

/-- **Conversion.** On a slice `E > |J|` with `Δ = j/(2a)`, `j = |J|`, the density-weighted
`H_n` equals the tip row at the box point `κ' = E/a`: `b' = √((E-|J|)/(4a)) = b_t(E/a, Δ)`. -/
lemma l6_slice_tip_eq {a E : ℝ} {J : ℤ} (ha0 : 0 < a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (N μ : ℕ) (hEJ : |(J : ℝ)| < E) :
    |nuTildeHn a (spinEvalT Φ) N μ (sliceMap J E)| *
        Real.exp (2 * π * Real.sqrt (2 * a * ((E + J) / 2)) +
          2 * π * Real.sqrt (2 * a * ((E - J) / 2))) =
      ‖tipRow a Φ N μ J.natAbs ((J.natAbs : ℝ) / (2 * a))
        ((btOf (E / a) ((J.natAbs : ℝ) / (2 * a)) : ℝ) : ℂ)‖ := by
  have hx0 : 0 ≤ |(J : ℝ)| := abs_nonneg _
  have hDj : ((J.natAbs : ℕ) : ℝ) = |(J : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hsumE : (sliceMap J E).1 + (sliceMap J E).2 = E := by
    simp only [sliceMap]; ring
  have hm0 : 0 ≤ (E - |(J : ℝ)|) / 2 := by linarith
  have hminEq : min (sliceMap J E).1 (sliceMap J E).2 = (E - |(J : ℝ)|) / 2 := by
    simp only [sliceMap]
    rcases abs_cases (J : ℝ) with ⟨habs, hJnn⟩ | ⟨habs, hJneg⟩
    · rw [habs]; exact min_eq_right (by linarith)
    · rw [habs]
      have e : (E - -(J : ℝ)) / 2 = (E + (J : ℝ)) / 2 := by ring
      rw [e]; exact min_eq_left (by linarith)
  have hnat : (round ((sliceMap J E).1 - (sliceMap J E).2)).natAbs = J.natAbs := by
    have h1 : (sliceMap J E).1 - (sliceMap J E).2 = (J : ℝ) := by
      simp only [sliceMap]; ring
    rw [h1, round_intCast]
  have hnu : nuTildeHn a (spinEvalT Φ) N μ (sliceMap J E) =
      h8Shift a Φ N μ J.natAbs (Real.sqrt ((E - |(J : ℝ)|) / 2 / (2 * a))) := by
    rw [nuTildeHn_spinEvalT, hnat, hminEq]
  have hΔx : (J.natAbs : ℝ) / (2 * a) = |(J : ℝ)| / (2 * a) := by rw [hDj]
  have hΔ0 : 0 ≤ (J.natAbs : ℝ) / (2 * a) := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hbt : btOf (E / a) ((J.natAbs : ℝ) / (2 * a)) =
      Real.sqrt ((E - |(J : ℝ)|) / 2 / (2 * a)) := by
    unfold btOf
    have hk : E / a - 2 * ((J.natAbs : ℝ) / (2 * a)) = (E - |(J : ℝ)|) / a := by
      rw [hΔx]; field_simp
    rw [hk, max_eq_right (div_nonneg (by linarith) ha0.le)]
    congr 1
    field_simp
    ring
  rw [hbt, norm_tipRow, h8F_eq_shift_real ha0 hΦ, Complex.norm_real, Real.norm_eq_abs,
    spinLC_ofReal hΔ0 (Real.sqrt_nonneg _), hnu]
  have hW := l6_weight_identity (a := a) (m := (E - |(J : ℝ)|) / 2) (D := |(J : ℝ)|) ha0 hm0 hx0
  rw [← hΔx] at hW
  have hexp := l6_exp_sym (a := a) (E := E) (J := (J : ℝ)) hEJ
  congr 2
  rw [hW, hexp]


/-- **Box case (covered).** On slices with `E/a ∈ [kLo, κ_*]` and `Δ = j/(2a) ∈ [5·10⁻⁵, 0.072]`,
the pointwise `(6K,3K)` bound with `K = nuTildeK a`, from `box_tip_all_gen`. -/
lemma l6_box_covered (E' : SpinZEnclosures) :
    ∃ a1 C : ℝ, 100 ≤ a1 ∧ 0 < C ∧ ∀ {a : ℝ}, a1 ≤ a → ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∀ (J : ℤ) (E : ℝ), |(J : ℝ)| < E → kLo * a ≤ E → E ≤ kappaStar * a →
      1 / 20000 ≤ (J.natAbs : ℝ) / (2 * a) → (J.natAbs : ℝ) / (2 * a) ≤ 72 / 1000 →
      |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) (sliceMap J E)| *
          Real.exp (2 * π * Real.sqrt (2 * a * ((E + J) / 2)) +
            2 * π * Real.sqrt (2 * a * ((E - J) / 2))) ≤
        C * (a ^ 23)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C, c, hC, hc, h⟩ := box_tip_all_gen E'
  obtain ⟨a1, ha1, hK⟩ := l6_eventually_K
  obtain ⟨a2, ha2, hexp⟩ := l6_exp_pow_le 29 hc
  refine ⟨max a1 a2, C, le_trans ha1 (le_max_left _ _), hC, fun {a} ha {Φ} hΦ J E hJE hlo hhi hΔlo hΔhi => ?_⟩
  have ha1' : a1 ≤ a := le_trans (le_max_left _ _) ha
  have ha2' : a2 ≤ a := le_trans (le_max_right _ _) ha
  have ha100 : (100 : ℝ) ≤ a := le_trans ha1 ha1'
  have ha0 : 0 < a := by linarith
  obtain ⟨hK1N, h9⟩ := hK a ha1'
  have hM0 : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
    integral_nonneg fun _ => abs_nonneg _
  rw [l6_slice_tip_eq ha0 hΦ (6 * nuTildeK a) (3 * nuTildeK a) hJE]
  have hκlo : kLo ≤ E / a := by rw [le_div_iff₀ ha0]; linarith
  have hκhi : E / a ≤ kappaStar := by rw [div_le_iff₀ ha0]; linarith
  have hb := h (N := 6 * nuTildeK a) (μ := 3 * nuTildeK a) ha100 (dvd_mul_right 6 (nuTildeK a))
    (by omega) (by omega) (by push_cast; linarith) hΦ rfl hΔlo hΔhi ⟨hκlo, hκhi⟩
  have he : Real.exp (-c * a) = Real.exp (-(c * a)) := by ring_nf
  have hq := hexp a ha2'
  rw [he] at hq
  have hpow : a ^ 6 * Real.exp (-(c * a)) ≤ (a ^ 23)⁻¹ := by
    have e : a ^ 6 * Real.exp (-(c * a)) = (a ^ 29 * Real.exp (-(c * a))) * (a ^ 23)⁻¹ := by
      field_simp
    rw [e]
    exact mul_le_of_le_one_left (by positivity) hq
  calc _ ≤ C * a ^ 6 * Real.exp (-(c * a)) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := hb
    _ = C * (a ^ 6 * Real.exp (-(c * a))) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by ring
    _ ≤ C * (a ^ 23)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) hM0


/-- **Scaled-tip case (covered).** For `δ = κ_* - E/a ∈ (0, 10⁻⁴]` below the cut
`E < l6Low K₁ a` (so `δ ≥ K₁ s²/t²`, `t = a^{1/3}`, `s = (log a)^{1/3}`) and `Δ ≤ 5·10⁻⁵`, the
pointwise `(6K,3K)` bound from `spinZ_scaledTip_poly_full` with window `0`, for `K₁ ≥ K₀`. -/
lemma l6_scaled_covered (E' : SpinZEnclosures) :
    ∃ K0 : ℝ, 1 ≤ K0 ∧ ∀ K1 : ℝ, K0 ≤ K1 → ∃ a1 C : ℝ, 100 ≤ a1 ∧ 0 < C ∧
      ∀ {a : ℝ}, a1 ≤ a → ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∀ (J : ℤ) (E : ℝ), |(J : ℝ)| < E → kappaStar * a - a / 10000 ≤ E → E < l6Low K1 a →
      (J.natAbs : ℝ) / (2 * a) ≤ 1 / 20000 →
      |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) (sliceMap J E)| *
          Real.exp (2 * π * Real.sqrt (2 * a * ((E + J) / 2)) +
            2 * π * Real.sqrt (2 * a * ((E - J) / 2))) ≤
        C * (a ^ 23)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨Cs, ε, c, m, hCs, hε, hc, hsc⟩ := spinZ_scaledTip_poly_full E'
  refine ⟨max 1 ((29 + 2 * (m : ℝ)) / c), le_max_left _ _, fun K1 hK1 => ?_⟩
  obtain ⟨a1, ha1, hK⟩ := l6_eventually_K
  refine ⟨max a1 3, Cs, le_trans ha1 (le_max_left _ _), hCs,
    fun {a} ha {Φ} hΦ J E hJE hκlo hElow hΔ => ?_⟩
  have ha1' : a1 ≤ a := le_trans (le_max_left _ _) ha
  have ha3 : (3 : ℝ) ≤ a := le_trans (le_max_right _ _) ha
  have ha100 : (100 : ℝ) ≤ a := le_trans ha1 ha1'
  have ha0 : 0 < a := by linarith
  obtain ⟨hK1N, h9⟩ := hK a ha1'
  have hK1one : 1 ≤ K1 := le_trans (le_max_left _ _) hK1
  have hcK : 29 + 2 * (m : ℝ) ≤ c * K1 := by
    have h1 : (29 + 2 * (m : ℝ)) / c ≤ K1 := le_trans (le_max_right _ _) hK1
    rw [div_le_iff₀ hc] at h1
    linarith
  have hlog0 : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
  have hlog1 : 1 ≤ Real.log a := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by simp]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, a ^ ((1 : ℝ) / 3) = t := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, (Real.log a) ^ ((1 : ℝ) / 3) = s := ⟨_, rfl⟩
  have ht3 : t ^ 3 = a := by rw [← htdef]; exact l6_cube_root ha0.le
  have hs3 : s ^ 3 = Real.log a := by rw [← hsdef]; exact l6_cube_root hlog0
  have ht1 : 1 ≤ t := by rw [← htdef]; exact Real.one_le_rpow (by linarith) (by norm_num)
  have hs1 : 1 ≤ s := by rw [← hsdef]; exact Real.one_le_rpow hlog1 (by norm_num)
  have htpos : 0 < t := by linarith
  have hspos : 0 < s := by linarith
  have ht_le : t ≤ a := by
    have h1 : 1 ≤ t ^ 2 := by nlinarith
    have h2 : t * 1 ≤ t * t ^ 2 := mul_le_mul_of_nonneg_left h1 htpos.le
    calc t = t * 1 := by ring
      _ ≤ t * t ^ 2 := h2
      _ = t ^ 3 := by ring
      _ = a := ht3
  have hLow : l6Low K1 a = kappaStar * a - K1 * t * s ^ 2 := by
    unfold l6Low
    rw [htdef, l6_rpow_two_thirds hlog0, hsdef]
  rw [hLow] at hElow
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = kappaStar - E / a := ⟨_, rfl⟩
  have hδlo : K1 * s ^ 2 / t ^ 2 ≤ δ := by
    have h1 : K1 * t * s ^ 2 < kappaStar * a - E := by linarith
    have h2 : K1 * t * s ^ 2 / a ≤ kappaStar - E / a := by
      rw [div_le_iff₀ ha0, sub_mul, div_mul_cancel₀ _ ha0.ne']
      linarith
    have h3 : K1 * s ^ 2 / t ^ 2 = K1 * t * s ^ 2 / a := by
      rw [← ht3]; field_simp
    rw [h3, hδ]; exact h2
  have hδpos : 0 < δ := by
    have : 0 < K1 * s ^ 2 / t ^ 2 :=
      div_pos (mul_pos (by linarith) (by positivity)) (by positivity)
    linarith
  have hδle : δ ≤ 1 / 10000 := by
    have : kappaStar - 1 / 10000 ≤ E / a := by
      rw [le_div_iff₀ ha0]; linarith
    rw [hδ]; linarith
  have hDv0 : 0 ≤ (J.natAbs : ℝ) / (2 * a) := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hdpos : 0 < δ + ((J.natAbs : ℝ) / (2 * a)) ^ 2 :=
    add_pos_of_pos_of_nonneg hδpos (sq_nonneg _)
  have hWin : ‖((btOf (E / a) ((J.natAbs : ℝ) / (2 * a)) : ℝ) : ℂ) -
      ((btOf (kappaStar - δ) ((J.natAbs : ℝ) / (2 * a)) : ℝ) : ℂ)‖ ≤
        ε ^ 2 * (δ + ((J.natAbs : ℝ) / (2 * a)) ^ 2) / 4 := by
    have e : kappaStar - δ = E / a := by rw [hδ]; ring
    rw [e, sub_self, norm_zero]
    exact div_nonneg (mul_nonneg (sq_nonneg _) hdpos.le) (by norm_num)
  have htip := hsc (a := a) (N := 6 * nuTildeK a) (μ := 3 * nuTildeK a) (j := J.natAbs)
    (Φ := Φ) (δ := δ) (Δ := (J.natAbs : ℝ) / (2 * a)) (d := δ + ((J.natAbs : ℝ) / (2 * a)) ^ 2)
    ha100 (dvd_mul_right 6 (nuTildeK a)) (by omega) (by omega) (by push_cast; linarith) hΦ rfl
    hδpos.le hδle hΔ rfl hdpos hWin
  rw [l6_slice_tip_eq ha0 hΦ (6 * nuTildeK a) (3 * nuTildeK a) hJE]
  -- the power of `d^{-m}`
  have hd_inv : (δ + ((J.natAbs : ℝ) / (2 * a)) ^ 2)⁻¹ ≤ a ^ 2 := by
    have hD : K1 * s ^ 2 / t ^ 2 ≤ δ + ((J.natAbs : ℝ) / (2 * a)) ^ 2 :=
      le_trans hδlo (le_add_of_nonneg_right (sq_nonneg _))
    apply inv_le_of_inv_le₀ (by positivity : (0 : ℝ) < a ^ 2)
    have h1 : (a ^ 2)⁻¹ ≤ 1 / t ^ 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ htpos.le ht_le 2)
    have h2 : 1 / t ^ 2 ≤ K1 * s ^ 2 / t ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  have hdpow : ((δ + ((J.natAbs : ℝ) / (2 * a)) ^ 2) ^ m)⁻¹ ≤ a ^ (2 * m) := by
    rw [← inv_pow, pow_mul]
    exact pow_le_pow_left₀ (inv_nonneg.2 hdpos.le) hd_inv m
  -- the exponent: `a·d√d ≥ K₁ log a`
  have hsqrtδ : s / t ≤ Real.sqrt δ := by
    have h1 : (s / t) ^ 2 ≤ δ := by
      rw [div_pow]
      calc s ^ 2 / t ^ 2 ≤ K1 * s ^ 2 / t ^ 2 :=
            div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        _ ≤ δ := hδlo
    calc s / t = Real.sqrt ((s / t) ^ 2) := (Real.sqrt_sq (div_nonneg hspos.le htpos.le)).symm
      _ ≤ Real.sqrt δ := Real.sqrt_le_sqrt h1
  have hsqrtd : Real.sqrt δ ≤ Real.sqrt (δ + ((J.natAbs : ℝ) / (2 * a)) ^ 2) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hmono : δ * Real.sqrt δ ≤
      (δ + ((J.natAbs : ℝ) / (2 * a)) ^ 2) * Real.sqrt (δ + ((J.natAbs : ℝ) / (2 * a)) ^ 2) :=
    mul_le_mul (le_add_of_nonneg_right (sq_nonneg _)) hsqrtd (Real.sqrt_nonneg _)
      (add_nonneg hδpos.le (sq_nonneg _))
  have hlow_ds : (K1 * s ^ 2 / t ^ 2) * (s / t) ≤ δ * Real.sqrt δ :=
    mul_le_mul hδlo hsqrtδ (div_nonneg hspos.le htpos.le) hδpos.le
  have hkey : a * ((K1 * s ^ 2 / t ^ 2) * (s / t)) = K1 * Real.log a := by
    rw [← hs3, ← ht3]
    field_simp
  have hexp_bound : (29 + 2 * (m : ℝ)) * Real.log a ≤
      c * a * ((δ + ((J.natAbs : ℝ) / (2 * a)) ^ 2) * Real.sqrt (δ + ((J.natAbs : ℝ) / (2 * a)) ^ 2)) := by
    have h1 : K1 * Real.log a ≤
        a * ((δ + ((J.natAbs : ℝ) / (2 * a)) ^ 2) * Real.sqrt (δ + ((J.natAbs : ℝ) / (2 * a)) ^ 2)) := by
      rw [← hkey]
      exact mul_le_mul_of_nonneg_left (le_trans hlow_ds hmono) ha0.le |>.trans' (le_refl _) |>.trans' (le_refl _) |> fun _ =>
        mul_le_mul_of_nonneg_left (le_trans hlow_ds hmono) ha0.le
    have h2 : c * (K1 * Real.log a) ≤ c * (a * ((δ + ((J.natAbs : ℝ) / (2 * a)) ^ 2) *
        Real.sqrt (δ + ((J.natAbs : ℝ) / (2 * a)) ^ 2))) := mul_le_mul_of_nonneg_left h1 hc.le
    have h3 : (29 + 2 * (m : ℝ)) * Real.log a ≤ c * K1 * Real.log a :=
      mul_le_mul_of_nonneg_right hcK hlog0
    have e1 : c * (K1 * Real.log a) = c * K1 * Real.log a := by ring
    have e2 : c * (a * ((δ + ((J.natAbs : ℝ) / (2 * a)) ^ 2) *
        Real.sqrt (δ + ((J.natAbs : ℝ) / (2 * a)) ^ 2))) = c * a * ((δ + ((J.natAbs : ℝ) / (2 * a)) ^ 2) *
        Real.sqrt (δ + ((J.natAbs : ℝ) / (2 * a)) ^ 2)) := by ring
    linarith
  have hexpN : Real.exp (-(c * a * ((δ + ((J.natAbs : ℝ) / (2 * a)) ^ 2) *
      Real.sqrt (δ + ((J.natAbs : ℝ) / (2 * a)) ^ 2)))) ≤ (a ^ (29 + 2 * m))⁻¹ := by
    have hpow : a ^ (29 + 2 * m) = Real.exp (((29 + 2 * m : ℕ) : ℝ) * Real.log a) := by
      rw [Real.exp_nat_mul, Real.exp_log ha0]
    rw [hpow, ← Real.exp_neg]
    apply Real.exp_le_exp.2
    push_cast
    linarith
  have hM0 : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
    integral_nonneg fun _ => abs_nonneg _
  have hCa : 0 ≤ Cs * a ^ 6 := mul_nonneg hCs.le (by positivity)
  calc _ ≤ Cs * a ^ 6 * ((δ + ((J.natAbs : ℝ) / (2 * a)) ^ 2) ^ m)⁻¹ *
          Real.exp (-(c * a * ((δ + ((J.natAbs : ℝ) / (2 * a)) ^ 2) *
            Real.sqrt (δ + ((J.natAbs : ℝ) / (2 * a)) ^ 2)))) *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := htip
    _ ≤ Cs * a ^ 6 * a ^ (2 * m) * (a ^ (29 + 2 * m))⁻¹ *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
        apply mul_le_mul_of_nonneg_right _ hM0
        apply mul_le_mul _ hexpN (Real.exp_nonneg _) (mul_nonneg hCa (by positivity))
        exact mul_le_mul_of_nonneg_left hdpow hCa
    _ = Cs * (a ^ 23)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
        rw [show a ^ (29 + 2 * m) = a ^ 23 * a ^ 6 * a ^ (2 * m) by ring]
        field_simp

/-- `l6Low K₁ a ≤ κ_* a` for `K₁ ≥ 0`, `a ≥ 1`. -/
lemma l6Low_le_kappa {K1 a : ℝ} (hK : 0 ≤ K1) (ha : 1 ≤ a) : l6Low K1 a ≤ kappaStar * a := by
  unfold l6Low
  have hlog : 0 ≤ Real.log a := Real.log_nonneg ha
  have h0 : 0 ≤ K1 * a ^ ((1 : ℝ) / 3) * Real.log a ^ ((2 : ℝ) / 3) :=
    mul_nonneg (mul_nonneg hK (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg hlog _)
  linarith

/-- **The uncovered region of `L6LowSlice`, as one narrow Prop.** The slice bound is assumed only
on the three regions that the box and scaled-tip covered lemmas do not reach:
`E/a < kLo`; `E/a < κ_* - 10⁻⁴` with `Δ < 5·10⁻⁵`; or `Δ > 0.072`. -/
def L6LowUncovered (K1 : ℝ) : Prop :=
  ∃ a0 C : ℝ, 0 < C ∧ 2 ≤ a0 ∧ ∀ a : ℝ, a0 ≤ a → ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
    ∀ (J : ℤ) (E : ℝ), |(J : ℝ)| < E → E < max (l6Low K1 a) 2 →
      (E < kLo * a ∨ (E < kappaStar * a - a / 10000 ∧ (J.natAbs : ℝ) / (2 * a) < 1 / 20000) ∨
        72 / 1000 < (J.natAbs : ℝ) / (2 * a)) →
      |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) (sliceMap J E)| *
          Real.exp (2 * π * Real.sqrt (2 * a * ((E + J) / 2)) +
            2 * π * Real.sqrt (2 * a * ((E - J) / 2))) ≤
        C * (a ^ 23)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)

/-- **Reduction.** For `K₁` above a fixed `K₀`, the uncovered Prop `L6LowUncovered K₁` gives
`L6LowSlice K₁`: the three covered regions come from `l6_box_covered` and `l6_scaled_covered`,
and the remaining cases are the uncovered region. -/
lemma L6LowSlice_of_uncovered (E' : SpinZEnclosures) :
    ∃ K0 : ℝ, ∀ K1 : ℝ, K0 ≤ K1 → L6LowUncovered K1 → L6LowSlice K1 := by
  obtain ⟨K0, hK0, hS⟩ := l6_scaled_covered E'
  refine ⟨K0, fun K1 hK1 hU => ?_⟩
  obtain ⟨a0u, Cu, hCu, ha0u, hUn⟩ := hU
  obtain ⟨a1s, Cs, ha1s, hCs, hSc⟩ := hS K1 hK1
  obtain ⟨a1b, Cb, ha1b, hCb, hBx⟩ := l6_box_covered E'
  have hK1nn : 0 ≤ K1 := le_trans zero_le_one (le_trans hK0 hK1)
  unfold L6LowSlice
  refine ⟨max (max a0u a1s) a1b, Cu + Cs + Cb, by linarith,
    le_trans (by linarith) (le_trans ha1b (le_max_right _ _)), fun a ha Φ hΦ J E hJE hElow => ?_⟩
  have ha0u' : a0u ≤ a := le_trans (le_trans (le_max_left a0u a1s) (le_max_left _ a1b)) ha
  have ha1s' : a1s ≤ a := le_trans (le_trans (le_max_right a0u a1s) (le_max_left _ a1b)) ha
  have ha1b' : a1b ≤ a := le_trans (le_max_right _ a1b) ha
  have ha100 : 100 ≤ a := le_trans ha1b ha1b'
  have ha0 : 0 < a := by linarith
  have ha1 : (1 : ℝ) ≤ a := by linarith
  have hM0 : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
    integral_nonneg fun _ => abs_nonneg _
  have hbig : ∀ x : ℝ, x ≤ Cu + Cs + Cb →
      x * (a ^ 23)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) ≤
        (Cu + Cs + Cb) * (a ^ 23)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
    intro x hx
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (by positivity)) hM0
  have hκa : (3 / 10 : ℝ) * a ≤ kappaStar * a :=
    mul_le_mul_of_nonneg_right kappaStar_gt_three_tenths.le ha0.le
  by_cases h1 : E < kLo * a
  · exact le_trans (hUn a ha0u' hΦ J E hJE hElow (Or.inl h1)) (hbig Cu (by linarith))
  push Not at h1
  by_cases h2 : 72 / 1000 < (J.natAbs : ℝ) / (2 * a)
  · exact le_trans (hUn a ha0u' hΦ J E hJE hElow (Or.inr (Or.inr h2))) (hbig Cu (by linarith))
  push Not at h2
  by_cases h3 : (J.natAbs : ℝ) / (2 * a) < 1 / 20000
  · by_cases h4 : E < kappaStar * a - a / 10000
    · exact le_trans (hUn a ha0u' hΦ J E hJE hElow (Or.inr (Or.inl ⟨h4, h3⟩)))
        (hbig Cu (by linarith))
    push Not at h4
    have hE2 : ¬ E < 2 := by intro h; linarith
    have hEl : E < l6Low K1 a := by
      rcases lt_max_iff.1 hElow with h | h
      · exact h
      · exact absurd h hE2
    exact le_trans (hSc ha1s' hΦ J E hJE h4 hEl h3.le) (hbig Cs (by linarith))
  push Not at h3
  have hEk : E ≤ kappaStar * a := by
    rcases lt_max_iff.1 hElow with h | h
    · linarith [l6Low_le_kappa hK1nn ha1]
    · linarith
  exact le_trans (hBx ha1b' hΦ J E hJE h1 hEk h3 h2) (hbig Cb (by linarith))


/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.kappaStar_gt_three_tenths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.kappaStar_gt_three_tenths

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l6_exp_sym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l6_exp_sym

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l6_slice_tip_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l6_slice_tip_eq

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l6_box_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l6_box_covered

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l6_scaled_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l6_scaled_covered

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l6Low_le_kappa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l6Low_le_kappa

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.L6LowSlice_of_uncovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.L6LowSlice_of_uncovered

end FormalResearch.ModularBootstrap.Spin.SpinZ
