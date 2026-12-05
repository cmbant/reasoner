module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL4BoxSlice
public import FormalResearch.ModularBootstrap.Spin.SpinZL6RangeIII
public import FormalResearch.ModularBootstrap.Spin.SpinZL6Localisation

/-!
# SPIN-Z Part L (L8, `spinnotes:L6`): range (ii), and `L6OutsideMissing` from the low-energy input

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.6 (`spinnotes:L6`),
range (ii): `5·10⁻⁵ ≤ Δ ≤ 0.072`, "the symbols of `spinnotes:K4`(2)-(3) have strictly negative linear
slopes ... and `eq:L29c` gives `e^{-ca}` at fixed `r > 0`".

* The disc form of the box tip bound, `box_tip_all_disc` (`SpinZL4BoxSlice`; `‖b' - b_t(κ', Δ)‖ ≤ R/4`),
  is needed because the slices of `l6RegII` with `t > κ_* a` have `κ' = t/a > κ_*`, i.e. `b' > b_t(κ_*, Δ)`;
  it is used at `κ' = κ_*`.
* Section 1: `l6_rangeII : L6RangeII CT K1 ρ` for every `ρ`, `K₁ > 0`, `CT`.
* Section 2: `L6OutsideMissing CT`, `L6OutsideBox CT` and `SpinZL6Localisation` from the single
  low-energy input `∃ K₁ > 0, L6LowE K₁`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Section 1: range (ii) -/

lemma kLo_le_kappaStar : kLo ≤ kappaStar := by
  unfold kLo kappaStar xiStar
  have h1 : (0.88 : ℝ) < Real.arsinh 1 := arsinh_one_gt_088
  have hpi : π < 3.15 := Real.pi_lt_d2
  have h2 : (0.27 : ℝ) < Real.arsinh 1 / π := by
    rw [lt_div_iff₀ Real.pi_pos]; linarith
  nlinarith

lemma measurableSet_l6RegII (K1 ρ a T : ℝ) : MeasurableSet (l6RegII K1 ρ a T) := by
  have hn : Measurable (fun p : ℝ × ℝ => (((round (p.1 - p.2)).natAbs : ℕ) : ℝ)) :=
    measurable_natAbs_round_sub
  have hsq : Measurable (fun p : ℝ × ℝ => Real.sqrt (min p.1 p.2 / (2 * a))) := by fun_prop
  have hEq : l6RegII K1 ρ a T =
      {p : ℝ × ℝ | l6Low K1 a ≤ p.1 + p.2} ∩ {p : ℝ × ℝ | p.1 + p.2 < T} ∩
      {p : ℝ × ℝ | 2 ≤ p.1 + p.2} ∩ {p : ℝ × ℝ | ρ < Real.sqrt (min p.1 p.2 / (2 * a))} ∩
      {p : ℝ × ℝ | 1 / 20000 < (((round (p.1 - p.2)).natAbs : ℕ) : ℝ) / (2 * a)} ∩
      {p : ℝ × ℝ | (((round (p.1 - p.2)).natAbs : ℕ) : ℝ) / (2 * a) ≤ 72 / 1000} := by
    ext p
    simp only [l6RegII, Set.mem_ofPred_eq, mem_inter_iff]
    tauto
  rw [hEq]
  exact (((((measurableSet_le measurable_const (measurable_fst.add measurable_snd)).inter
    (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)).inter
    (measurableSet_le measurable_const (measurable_fst.add measurable_snd))).inter
    (measurableSet_lt measurable_const hsq)).inter
    (measurableSet_lt measurable_const (hn.div_const _))).inter
    (measurableSet_le (hn.div_const _) measurable_const)

/-- **Range (ii) of Lemma L.6 (proved from `box_tip_all_disc`).**  For every `ρ` and `K₁ > 0` the
absolute mass of `H_n = nuTildeHn a Φ (6K) (3K)` against `dν̃_V` on `l6RegII K1 ρ a T`
(`5·10⁻⁵ < Δ = j/(2a) ≤ 0.072`, `l6Low ≤ t < T`) is `O(a^{-20}) M[Φ]`, for `T` in the window
`|T - κ_* a| ≤ C_T a^{1/3}`. -/
theorem l6_rangeII (E : SpinZEnclosures) {CT K1 ρ : ℝ} (hK1 : 0 < K1) :
    L6RangeII CT K1 ρ := by
  set CT' : ℝ := max CT 0 with hCT'def
  have hCT0 : 0 ≤ CT' := le_max_right _ _
  obtain ⟨C, c, R, hC, hc, hR, hbox⟩ := box_tip_all_disc E
  obtain ⟨a1, ha1, hK⟩ := l6_eventually_K
  obtain ⟨a2, ha2, hwin⟩ := l6_window hCT0
  obtain ⟨a3, ha3, hexp⟩ := l6_exp_pow_le 29 hc
  set θ : ℝ := 3 * R / 20 with hθdef
  have hθ : 0 < θ := by positivity
  obtain ⟨a4, ha4, hsm⟩ := l6_window_small (K1 := K1) (CT := CT') hK1.le hθ
  refine ⟨max (max a1 a2) (max a3 a4), 1792 * π ^ 4 * C, by positivity, ?_⟩
  intro a ha T hTw Φ hΦ
  have ha1' : a1 ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have ha2' : a2 ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
  have ha3' : a3 ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha
  have ha4' : a4 ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha
  have ha100 : (100 : ℝ) ≤ a := le_trans ha1 ha1'
  have ha0 : 0 < a := by linarith
  have ha1le : (1 : ℝ) ≤ a := by linarith
  have hA2 : (2 : ℝ) ≤ a := by linarith
  obtain ⟨hK1N, h9⟩ := hK a ha1'
  have hTw' : |T - kappaStar * a| ≤ CT' * a ^ ((1 : ℝ) / 3) :=
    hTw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ha0.le _))
  obtain ⟨hT0, hT2⟩ := hwin a ha2' T hTw'
  have hlog0 : 0 ≤ Real.log a := Real.log_nonneg ha1le
  set t : ℝ := a ^ ((1 : ℝ) / 3) with htdef
  set s : ℝ := (Real.log a) ^ ((1 : ℝ) / 3) with hsdef
  have ht3 : t ^ 3 = a := l6_cube_root ha0.le
  have ht0 : 0 ≤ t := Real.rpow_nonneg ha0.le _
  have hL2 : (Real.log a) ^ ((2 : ℝ) / 3) = s ^ 2 := l6_rpow_two_thirds hlog0
  have hLow : l6Low K1 a = kappaStar * a - K1 * t * s ^ 2 := by
    unfold l6Low
    rw [hL2, ← htdef]
  have hsm' : K1 * s ^ 2 + CT' ≤ θ * t ^ 2 := hsm a ha4'
  have hWθ : (K1 * s ^ 2 + CT') * t ≤ θ * a := by
    calc (K1 * s ^ 2 + CT') * t ≤ θ * t ^ 2 * t := mul_le_mul_of_nonneg_right hsm' ht0
      _ = θ * t ^ 3 := by ring
      _ = θ * a := by rw [ht3]
  have hM0 : 0 ≤ ∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a) :=
    integral_nonneg fun _ => abs_nonneg _
  have hΦc : Continuous (spinEvalT Φ) := continuous_spinEvalT hΦ
  set M : ℝ := ∫ q : ℝ × ℝ, |spinEvalT Φ q| ∂(muPlus a) with hMdef
  set Bnd : ℝ := C * a ^ 6 * Real.exp (-(c * a)) * M with hBnd
  have hBnd0 : 0 ≤ Bnd := by rw [hBnd]; positivity
  have hNμ : (((6 * nuTildeK a : ℕ) : ℝ) + ((3 * nuTildeK a : ℕ) : ℝ)) ≤ a := by
    push_cast; linarith
  have hS2 : l6RegII K1 ρ a T ⊆ {p : ℝ × ℝ | 2 ≤ p.1 + p.2} := fun p hp => hp.2.2.1
  have hST : l6RegII K1 ρ a T ⊆ {p : ℝ × ℝ | p.1 + p.2 < T} := fun p hp => hp.2.1
  have key := l6_transfer (a := a) (T := T) hA2 hT0 (N := 6 * nuTildeK a) (μ := 3 * nuTildeK a)
    hΦc (measurableSet_l6RegII K1 ρ a T) hST hS2 hBnd0 (fun J E hJE hET hmem => by
      have hmem0 := hmem
      simp only [l6RegII, Set.mem_ofPred_eq] at hmem0
      obtain ⟨hlow, _, h2, _, hΔ20k, hΔ72⟩ := hmem0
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
      have hDj : ((J.natAbs : ℕ) : ℝ) = |(J : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      rw [hnat, hDj] at hΔ20k hΔ72
      set x : ℝ := |(J : ℝ)| with hxdef
      have hx0 : 0 ≤ x := abs_nonneg _
      set Δ : ℝ := (J.natAbs : ℝ) / (2 * a) with hΔdef
      have hΔx : Δ = x / (2 * a) := by rw [hΔdef, hDj]
      have hΔ0 : 0 ≤ Δ := by rw [hΔx]; positivity
      have hΔ20k' : 1 / 20000 ≤ Δ := by rw [hΔx]; exact hΔ20k.le
      have hΔ72' : Δ ≤ 72 / 1000 := by rw [hΔx]; exact hΔ72
      set b : ℝ := Real.sqrt ((E - x) / 2 / (2 * a)) with hbdef
      have hb0 : 0 ≤ b := Real.sqrt_nonneg _
      have hb2 : b ^ 2 = (E - x) / 2 / (2 * a) :=
        Real.sq_sqrt (div_nonneg hm0 (by positivity))
      have hElow : kappaStar * a - K1 * t * s ^ 2 ≤ E := by
        rw [hsumE] at hlow; rw [← hLow]; exact hlow
      have hEup : E - kappaStar * a ≤ CT' * t := by
        have := (abs_le.1 hTw').2
        linarith
      have hEabs : |E - kappaStar * a| ≤ (K1 * s ^ 2 + CT') * t := by
        have e1 : (K1 * s ^ 2 + CT') * t = K1 * t * s ^ 2 + CT' * t := by ring
        have f1 : 0 ≤ CT' * t := mul_nonneg hCT0 ht0
        have f2 : 0 ≤ K1 * t * s ^ 2 := mul_nonneg (mul_nonneg hK1.le ht0) (sq_nonneg s)
        rw [abs_le]
        constructor <;> linarith
      have hEθ : |E - kappaStar * a| ≤ θ * a := hEabs.trans hWθ
      have hEθ' := abs_le.1 hEθ
      have hkL : kLo ≤ kappaStar := kLo_le_kappaStar
      have hκΔ0 : 0 ≤ kappaStar - 2 * Δ := by unfold kLo at hkL; linarith
      set bt : ℝ := btOf kappaStar Δ with hbtdef
      have hbt3 : 3 / 20 < bt := boxBtOf_gt_three_twentieths hkL (by linarith)
      have hbt0 : 0 < bt := by linarith
      have hbt2 : bt = Real.sqrt ((kappaStar - 2 * Δ) / 4) := by
        rw [hbtdef]; unfold btOf; rw [max_eq_right hκΔ0]
      have hbt2' : bt ^ 2 = (kappaStar - 2 * Δ) / 4 := by
        rw [hbt2]; exact Real.sq_sqrt (by linarith)
      have hdiff : b ^ 2 - bt ^ 2 = (E - kappaStar * a) / (4 * a) := by
        rw [hb2, hbt2', hΔx]; field_simp; ring
      have hprod : |b - bt| * (b + bt) = |(E - kappaStar * a) / (4 * a)| := by
        rw [← hdiff, ← abs_of_nonneg (add_nonneg hb0 hbt0.le), ← abs_mul]
        congr 1; ring
      have hwin1 : |b - bt| * (3 / 20) ≤ θ / 4 := by
        have h1 : |b - bt| * (3 / 20) ≤ |b - bt| * (b + bt) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        rw [hprod, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * a)] at h1
        refine h1.trans ?_
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hwin : |b - bt| ≤ R / 4 := by
        have h2 : |b - bt| * (3 / 20) ≤ (R / 4) * (3 / 20) := by rw [hθdef] at hwin1; linarith
        exact le_of_mul_le_mul_right h2 (by norm_num)
      have hbR : ‖(b : ℂ) - ((btOf kappaStar Δ : ℝ) : ℂ)‖ ≤ R / 4 := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hwin
      have hfx := hbox (a := a) (N := 6 * nuTildeK a) (μ := 3 * nuTildeK a) (j := J.natAbs)
        (Φ := Φ) (Δ := Δ) (κ' := kappaStar) (b' := (b : ℂ)) ha100 (dvd_mul_right 6 _) (by omega)
        (by omega) hNμ hΦ hΔdef hΔ20k' hΔ72' ⟨hkL, le_rfl⟩ hbR
      rw [norm_tipRow] at hfx
      have hlc : (spinLC Δ (b : ℂ)).re = spinL Δ b := spinLC_ofReal hΔ0 hb0
      rw [hlc, h8F_eq_shift_real ha0 hΦ, Complex.norm_real, Real.norm_eq_abs] at hfx
      have hW := l6_weight_identity (a := a) (m := (E - x) / 2) (D := x) ha0 hm0 hx0
      rw [hΔx, hW] at hfx
      have hnu : nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) (sliceMap J E) =
          h8Shift a Φ (6 * nuTildeK a) (3 * nuTildeK a) J.natAbs b := by
        rw [nuTildeHn_spinEvalT, hnat, hminEq]
      have hexp_eq : 2 * π * Real.sqrt (2 * a * ((E + J) / 2)) +
          2 * π * Real.sqrt (2 * a * ((E - J) / 2)) =
          2 * π * (Real.sqrt (2 * a * ((E - x) / 2 + x)) +
            Real.sqrt (2 * a * ((E - x) / 2))) := by
        rcases abs_cases (J : ℝ) with ⟨habs, hJnn⟩ | ⟨habs, hJneg⟩
        · rw [hxdef, habs]
          have e1 : (E - (J : ℝ)) / 2 + (J : ℝ) = (E + (J : ℝ)) / 2 := by ring
          rw [e1]; ring
        · rw [hxdef, habs]
          have e1 : (E - -(J : ℝ)) / 2 + -(J : ℝ) = (E - (J : ℝ)) / 2 := by ring
          have e2 : (E - -(J : ℝ)) / 2 = (E + (J : ℝ)) / 2 := by ring
          rw [e1, e2]; ring
      rw [hexp_eq, hnu]
      exact hfx)
  -- the arithmetic
  have hceil : (⌈T⌉₊ : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one hT0.le).le
  have hP : 2 * (⌈T⌉₊ : ℝ) + 1 ≤ 7 * a := by linarith
  have hTT : T * T ≤ 4 * a ^ 2 := by nlinarith
  have hq : a ^ 9 * Real.exp (-(c * a)) ≤ (a ^ 20)⁻¹ := by
    have h1 : a ^ 9 * Real.exp (-(c * a)) =
        (a ^ 29 * Real.exp (-c * a)) * (a ^ 20)⁻¹ := by
      rw [show (29 : ℕ) = 9 + 20 from rfl, pow_add, neg_mul]
      field_simp
    rw [h1]
    exact mul_le_of_le_one_left (by positivity) (hexp a ha3')
  have hE0 := (Real.exp_pos (-(c * a))).le
  have hnum : 64 * π ^ 4 * T * Bnd * T * (2 * (⌈T⌉₊ : ℝ) + 1) ≤
      1792 * π ^ 4 * C * (a ^ 20)⁻¹ * M := by
    have hX : 0 ≤ Real.exp (-(c * a)) := hE0
    calc 64 * π ^ 4 * T * Bnd * T * (2 * (⌈T⌉₊ : ℝ) + 1)
        = (64 * π ^ 4 * Bnd) * (T * T) * (2 * (⌈T⌉₊ : ℝ) + 1) := by ring
      _ ≤ (64 * π ^ 4 * (C * a ^ 6 * Real.exp (-(c * a)) * M)) * (4 * a ^ 2) * (7 * a) := by
          rw [hBnd]; gcongr
      _ = 1792 * π ^ 4 * C * M * (a ^ 9 * Real.exp (-(c * a))) := by ring
      _ ≤ 1792 * π ^ 4 * C * M * (a ^ 20)⁻¹ :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = 1792 * π ^ 4 * C * (a ^ 20)⁻¹ * M := by ring
  exact key.trans (ENNReal.ofReal_le_ofReal hnum)


/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l6_rangeII' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms l6_rangeII

/-! ### Section 2: assembly from the low-energy input -/

/-- **`L6OutsideMissing` from the low-energy input alone.**  Ranges (i) (`l6_rangeI`), (ii)
(`l6_rangeII`), (iii) (`l6_rangeIII`) and (iv) (`l6_rangeIV`) hold for every `K₁ > 0` (range (iv) and
(iii) at the common `ρ` of `l6_rangeIII_iv`, range (ii) for every `ρ`), so the one `K₁` of
`L6OutsideMissing` is the `K₁` of the low-energy input. -/
theorem l6OutsideMissing_of_lowE (E : SpinZEnclosures) (CT : ℝ)
    (hLow : ∃ K1 : ℝ, 0 < K1 ∧ L6LowE K1) : L6OutsideMissing CT := by
  obtain ⟨K1, hK1, hL⟩ := hLow
  obtain ⟨ρ, hρ, hIV, hIII⟩ := l6_rangeIII_iv E
  exact ⟨K1, ρ, hK1, hρ, hIV, hL, l6_rangeII E hK1, hIII CT K1 hK1⟩

lemma l6OutsideBox_mono {CT CT' : ℝ} (h : CT ≤ CT') (hO : L6OutsideBox CT') : L6OutsideBox CT := by
  obtain ⟨K1, C1, hK1, hC1, a0, C, hC, hb⟩ := hO
  refine ⟨K1, C1, hK1, hC1, max a0 1, C, hC, fun a ha T hT Φ hΦ => ?_⟩
  have ha1 : 1 ≤ a := le_trans (le_max_right _ _) ha
  have hpow : 0 ≤ a ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
  exact hb a (le_trans (le_max_left _ _) ha) T
    (hT.trans (mul_le_mul_of_nonneg_right h hpow)) hΦ

/-- **Lemma L.6(a) from the low-energy input alone** (`l6_outside_of_missing` with
`l6OutsideMissing_of_lowE`). -/
theorem l6OutsideBox_of_lowE (E : SpinZEnclosures) (hLow : ∃ K1 : ℝ, 0 < K1 ∧ L6LowE K1)
    (CT : ℝ) : L6OutsideBox CT := by
  refine l6OutsideBox_mono (le_max_left CT 0) ?_
  exact l6_outside_of_missing E (le_max_right CT 0) (l6OutsideMissing_of_lowE E (max CT 0) hLow)

/-- **`SpinZL6Localisation` from the low-energy input alone.** -/
theorem spinZL6Localisation_of_lowE (E : SpinZEnclosures) (hLow : ∃ K1 : ℝ, 0 < K1 ∧ L6LowE K1) :
    SpinZL6Localisation :=
  spinZL6Localisation_of_outsideBox (l6OutsideBox_of_lowE E hLow)

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l6OutsideMissing_of_lowE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms l6OutsideMissing_of_lowE

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l6OutsideBox_of_lowE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms l6OutsideBox_of_lowE

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZL6Localisation_of_lowE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZL6Localisation_of_lowE

end FormalResearch.ModularBootstrap.Spin.SpinZ
