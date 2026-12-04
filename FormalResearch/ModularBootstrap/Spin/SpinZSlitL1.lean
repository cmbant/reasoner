module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZSlitRow

/-!
# SPIN-Z Part L (L1a, part ii): origin fibre and the slit `L¹` bounds `eq:L19` and `isl:eq-F29`

Paper II, `spinning_integer_poincare.tex`, Section `isl:F4` (`isl:eq-F29`), and Paper III,
`spinning_integer_liouville.tex`, Lemma `spinnotes:L2`(2) (origin `(1,0)` fibre floor) and
Lemma `spinnotes:L3`(1) (`eq:L19`).

Proved:
* `slit_origin_beff_le`: on the origin fibre `(j' = r_L = r_R = 0)` for `0 < x < 1 / √(2a)`
  (`a ≥ 100`), the `(1,0)` Narain fibre floor `ρ_B(4ax², 0) ≥ (1/32) e^{2γa}` (`rhoFib_10_ge`,
  `spinnotes:L2`(2)) absorbs `exp(8 π a x) ≤ e^{2γa}` and gives the `lintegral` bound
  `≤ (8 / a) * ∫⁻ F ∂(narainBeff a)`.
* `slit_single_term_muPlus_le`: combining `slit_single_row_nuV_le` (`SpinZSlitRow`) and
  `slit_origin_beff_le` gives, for every `a ≥ 100` and `r_L, r_R ≤ a`, the full half-line
  `(0, ∞)` single-term bound `≤ 36 a * ∫⁻ F ∂(muPlus a)`.
* **`spinZ_eqL19`** (`eq:L19`, `spinnotes:L3`(1)): summing the eight terms of `h8F` via
  `h8F_eq_shift_real` (`SpinZH8Shift`), reflecting `(-∞, 0)` onto `(0, ∞)` by evenness, and
  converting once via `spinZ_L0b_part1` (`SpinZBeffBound`) yields both `Integrable` and the
  global `L¹` bound `≤ C a M[Φ]` on `ℝ` for all `a ≥ 100`, `N + μ ≤ a`, and arbitrary `j' : ℕ`.
* **`spinZ_eqF29`** (`isl:eq-F29`, `isl:F4`): derived directly from `spinZ_eqL19` at `j' = j + ℓ`
  by restriction to `x > b_t` (`0 ≤ b_t`) and `1 + √((j + ℓ)/(2a)) ≤ 2 (1 + √(ℓ/a))` for
  `j/(2a) ≤ 1`, with no `c₀` lower-bound condition.
-/

@[expose] public section

open scoped Real ENNReal
open MeasureTheory Set

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-! ### Section 1: Origin fibre `(j' = r_L = r_R = 0)` on `(0, 1 / √(2a))` -/

/-- For `a ≥ 100` and `0 < x < 1 / √(2a)`, `8 π a x ≤ 2 γ a`, so `exp(12 a spinL 0 x) ≤ Λ_a`. -/
lemma slit_origin_exp_le_lamA {a x : ℝ} (ha : 100 ≤ a) (hx0 : 0 < x)
    (hx1 : x < 1 / Real.sqrt (2 * a)) :
    Real.exp (12 * a * spinL 0 x) ≤ lamA a := by
  have ha0 : 0 < a := by linarith
  have hsq2a : 0 < Real.sqrt (2 * a) := Real.sqrt_pos.mpr (by positivity)
  have h4ax2 : 4 * a * x ^ 2 < 2 := by
    have h1 : x * Real.sqrt (2 * a) < 1 := (lt_div_iff₀ hsq2a).mp hx1
    have h2 : (x * Real.sqrt (2 * a)) ^ 2 < 1 ^ 2 :=
      pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
    linarith
  have hspin : 12 * a * spinL 0 x = 8 * π * a * x := by
    rw [twelve_mul_spinL, add_zero, Real.sqrt_sq hx0.le, abs_of_pos hx0]
    ring
  rw [hspin]
  unfold lamA
  refine Real.exp_le_exp.mpr ?_
  have hg : (9 : ℝ) / 10 < gammaK := gammaK_gt
  have hp : π < 3.15 := Real.pi_lt_d2
  have hp0 : 0 < π := Real.pi_pos
  have hπ2 : π ^ 2 < 9.93 := by nlinarith
  have hsq_lhs : (4 * π * a * x) ^ 2 = 4 * π ^ 2 * a * (4 * a * x ^ 2) := by ring
  have hbound : (4 * π * a * x) ^ 2 < (gammaK * a) ^ 2 := by
    have h1 : 4 * π ^ 2 * a * (4 * a * x ^ 2) < 8 * π ^ 2 * a := by
      have hpos : 0 < 4 * π ^ 2 * a := by positivity
      nlinarith
    have h2 : 8 * π ^ 2 * a < 80 * a := by nlinarith
    have h3 : 81 * a ≤ 0.81 * a ^ 2 := by nlinarith
    have h4 : 0.81 * a ^ 2 ≤ (gammaK * a) ^ 2 := by
      have h9 : 0.9 * a ≤ gammaK * a := by nlinarith
      have := pow_le_pow_left₀ (by positivity) h9 2
      nlinarith
    linarith
  have hlt : 4 * π * a * x < gammaK * a := by
    by_contra hc
    have hc' : gammaK * a ≤ 4 * π * a * x := not_lt.mp hc
    have hga0 : 0 ≤ gammaK * a := by nlinarith
    have : (gammaK * a) ^ 2 ≤ (4 * π * a * x) ^ 2 := pow_le_pow_left₀ hga0 hc' 2
    linarith
  linarith

/-- Pointwise `(1, 0)` Narain fibre floor (`spinnotes:L2`(2), `spinnotes:L3`(1)):
for `0 < E < 2` and any `ρB` satisfying `NarainDominates a ρB`, `Λ_a / 32 ≤ ρB E 0`. -/
lemma rhoB_origin_floor {a E : ℝ} (hE0 : 0 < E) (hE2 : E < 2) {ρB : ℝ → ℤ → ℝ}
    (hd : NarainDominates a ρB) :
    lamA a / 32 ≤ ρB E 0 := by
  have h10 := rhoFib_10_ge (a := a) (s := E / 2) (by linarith)
  have e2 : 2 * (E / 2) = E := by ring
  rw [e2] at h10
  have hd10 := hd.fib_10 E hE0
  have hmin : min 1 (E / 2) = E / 2 := min_eq_right (by linarith)
  rw [hmin] at h10
  have hden : (1 + E / 2) ^ 2 ≤ 4 := by nlinarith
  have hΛ := lamA_pos a
  have h3 : E / 32 ≤ 1 / 4 * (E / 2) / (1 + E / 2) ^ 2 := by
    have : 1 / 4 * (E / 2) / 4 ≤ 1 / 4 * (E / 2) / (1 + E / 2) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    linarith
  have hfl : E / 32 * lamA a ≤ ρB E 0 * E :=
    calc E / 32 * lamA a
        ≤ 1 / 4 * (E / 2) / (1 + E / 2) ^ 2 * lamA a := mul_le_mul_of_nonneg_right h3 hΛ.le
      _ ≤ rhoFib Rone a E * E := h10
      _ ≤ ρB E 0 * E := mul_le_mul_of_nonneg_right hd10 hE0.le
  have : E * (lamA a / 32) ≤ E * ρB E 0 := by linarith
  exact le_of_mul_le_mul_left this hE0

/-- **Origin fibre bound (`spinnotes:L2`(2), `spinnotes:L3`(1))**:
for `a ≥ 100` and measurable `F : ℝ × ℝ → ENNReal`, the `(j' = r_L = r_R = 0)` slit integral
over `(0, 1 / √(2a))` is at most `(8 / a) * ∫⁻ F ∂(narainBeff a)`. -/
theorem slit_origin_beff_le {a : ℝ} (ha : 100 ≤ a) {F : ℝ × ℝ → ENNReal} (hF : Measurable F) :
    ∫⁻ x in Ioo (0 : ℝ) (1 / Real.sqrt (2 * a)),
      F (2 * a * x ^ 2, 2 * a * x ^ 2) *
        ENNReal.ofReal (slitW 0 x * Real.exp (12 * a * spinL 0 x)) ≤
      ENNReal.ofReal (8 / a) * ∫⁻ p, F p ∂(narainBeff a) := by
  have ha0 : 0 < a := by linarith
  obtain ⟨ρB, hρB_nn, hρB_meas, hd, hρB_le⟩ := exists_measurable_narainDominates a
  set b1 : ℝ := 1 / Real.sqrt (2 * a) with hb1_def
  have hb1_pos : 0 < b1 := by dsimp [b1]; positivity
  have hslice_eq : ∀ x : ℝ, sliceMap 0 (4 * a * x ^ 2 + 0) = (2 * a * x ^ 2, 2 * a * x ^ 2) := by
    intro x
    unfold sliceMap
    ext <;> simp <;> ring
  have hpt : ∀ x ∈ Ioo (0 : ℝ) b1,
      F (2 * a * x ^ 2, 2 * a * x ^ 2) *
        ENNReal.ofReal (slitW 0 x * Real.exp (12 * a * spinL 0 x)) ≤
      ENNReal.ofReal (4 / a) *
        (ENNReal.ofReal (8 * a * x) *
          (F (sliceMap 0 (4 * a * x ^ 2 + 0)) * ENNReal.ofReal (ρB (4 * a * x ^ 2 + 0) 0))) := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < b1 := hx.2
    have hsq2a : 0 < Real.sqrt (2 * a) := Real.sqrt_pos.mpr (by positivity)
    have hE0 : 0 < 4 * a * x ^ 2 := by positivity
    have hE2 : 4 * a * x ^ 2 < 2 := by
      have h1 : x * Real.sqrt (2 * a) < 1 := (lt_div_iff₀ hsq2a).mp hx1
      have h2 : (x * Real.sqrt (2 * a)) ^ 2 < 1 ^ 2 :=
        pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
      linarith
    have hx_le1 : x ≤ 1 := by
      have : x ^ 2 < 1 := by nlinarith
      nlinarith
    have hw_le : slitW 0 x ≤ x := by
      rw [slitW_of_nonneg hx0.le, Real.sqrt_zero, add_zero]
      have h1 : min 1 (x ^ 2) ≤ x ^ 2 := min_le_right _ _
      have h2 : x ^ 2 ≤ x := by nlinarith
      have h3 : min 1 (x ^ 2) / (1 + x) ≤ min 1 (x ^ 2) / 1 :=
        div_le_div_of_nonneg_left (le_min zero_le_one (sq_nonneg x)) zero_lt_one (by linarith)
      linarith
    have hexp := slit_origin_exp_le_lamA ha hx0 hx1
    have hfl := rhoB_origin_floor hE0 hE2 hd
    have hreal : slitW 0 x * Real.exp (12 * a * spinL 0 x) ≤
        (4 / a) * (8 * a * x) * ρB (4 * a * x ^ 2) 0 := by
      have h1 : slitW 0 x * Real.exp (12 * a * spinL 0 x) ≤ x * lamA a :=
        mul_le_mul hw_le hexp (Real.exp_pos _).le hx0.le
      have h2 : x * lamA a ≤ x * (32 * ρB (4 * a * x ^ 2) 0) :=
        mul_le_mul_of_nonneg_left (by linarith) hx0.le
      have h3 : x * (32 * ρB (4 * a * x ^ 2) 0) = (4 / a) * (8 * a * x) * ρB (4 * a * x ^ 2) 0 := by
        field_simp [ha0.ne']
        ring
      linarith
    rw [hslice_eq x, add_zero]
    have hofReal :
        ENNReal.ofReal (slitW 0 x * Real.exp (12 * a * spinL 0 x)) ≤
        ENNReal.ofReal (4 / a) * ENNReal.ofReal (8 * a * x) * ENNReal.ofReal (ρB (4 * a * x ^ 2) 0) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hreal
    calc F (2 * a * x ^ 2, 2 * a * x ^ 2) *
          ENNReal.ofReal (slitW 0 x * Real.exp (12 * a * spinL 0 x))
        ≤ F (2 * a * x ^ 2, 2 * a * x ^ 2) *
            (ENNReal.ofReal (4 / a) * ENNReal.ofReal (8 * a * x) *
              ENNReal.ofReal (ρB (4 * a * x ^ 2) 0)) := by
          gcongr
      _ = ENNReal.ofReal (4 / a) *
            (ENNReal.ofReal (8 * a * x) *
              (F (2 * a * x ^ 2, 2 * a * x ^ 2) * ENNReal.ofReal (ρB (4 * a * x ^ 2) 0))) := by
          ring
  have hJle : |((0 : ℤ) : ℝ)| ≤ 4 * a * (0 : ℝ) ^ 2 + 0 := by simp
  have hrow := slit_Ioo_row_beff_le ha0 hρB_meas hρB_le 0 0 le_rfl hb1_pos.le hJle hF
  calc ∫⁻ x in Ioo (0 : ℝ) b1,
        F (2 * a * x ^ 2, 2 * a * x ^ 2) *
          ENNReal.ofReal (slitW 0 x * Real.exp (12 * a * spinL 0 x))
      ≤ ∫⁻ x in Ioo (0 : ℝ) b1,
          ENNReal.ofReal (4 / a) *
            (ENNReal.ofReal (8 * a * x) *
              (F (sliceMap 0 (4 * a * x ^ 2 + 0)) * ENNReal.ofReal (ρB (4 * a * x ^ 2 + 0) 0))) :=
        setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall hpt)
    _ = ENNReal.ofReal (4 / a) *
          ∫⁻ x in Ioo (0 : ℝ) b1,
            ENNReal.ofReal (8 * a * x) *
              (F (sliceMap 0 (4 * a * x ^ 2 + 0)) * ENNReal.ofReal (ρB (4 * a * x ^ 2 + 0) 0)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (4 / a) * (2 * ∫⁻ p, F p ∂(narainBeff a)) :=
        mul_le_mul_right hrow _
    _ = ENNReal.ofReal (8 / a) * ∫⁻ p, F p ∂(narainBeff a) := by
        rw [← mul_assoc]
        congr 1
        have h2 : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
        rw [h2, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-! ### Section 2: Full positive-ray single-term bound against `muPlus a` -/

/-- Splitting `∫⁻ in Ioi 0` at a point `b > 0` into `Ioo 0 b` and `Ioi b`. -/
lemma lintegral_Ioi_split {b : ℝ} (hb : 0 < b) (g : ℝ → ENNReal) :
    ∫⁻ x in Ioi (0 : ℝ), g x = (∫⁻ x in Ioo (0 : ℝ) b, g x) + ∫⁻ x in Ioi b, g x := by
  have hunion : Ioi (0 : ℝ) = (Ioo (0 : ℝ) b ∪ Ioi b) ∪ {b} := by
    ext x
    simp only [mem_Ioi, mem_union, mem_Ioo, mem_singleton_iff]
    constructor
    · intro hx
      rcases lt_trichotomy x b with h | h | h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    · rintro ((⟨hx, _⟩ | hx) | rfl)
      · exact hx
      · exact hb.trans hx
      · exact hb
  have hdisj : Disjoint (Ioo (0 : ℝ) b) (Ioi b) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_gt hx1.2 hx2
  have hnull : volume ({b} : Set ℝ) = 0 := Real.volume_singleton
  have hae : (Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] (Ioo (0 : ℝ) b ∪ Ioi b) := by
    rw [hunion]
    exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr hnull)
  rw [setLIntegral_congr hae, lintegral_union measurableSet_Ioi hdisj]

/-- **Full-ray `(0, ∞)` single-term bound against `muPlus a`**:
for `a ≥ 100`, `j', r_L, r_R : ℕ` with `r_L, r_R ≤ a`, and measurable `F : ℝ × ℝ → ENNReal`,
the slit `lintegral` along `x ↦ (2 a x² + j' + r_L, 2 a x² + r_R)` on `(0, ∞)` is at most
`36 a * ∫⁻ F ∂(muPlus a)`. -/
theorem slit_single_term_muPlus_le {a : ℝ} (ha : 100 ≤ a) {j' rL rR : ℕ}
    (hrL : (rL : ℝ) ≤ a) (hrR : (rR : ℝ) ≤ a)
    {F : ℝ × ℝ → ENNReal} (hF : Measurable F) :
    ∫⁻ x in Ioi (0 : ℝ),
      F (2 * a * x ^ 2 + (j' : ℝ) + (rL : ℝ), 2 * a * x ^ 2 + (rR : ℝ)) *
        ENNReal.ofReal (slitW ((j' : ℝ) / (2 * a)) x *
          Real.exp (12 * a * spinL ((j' : ℝ) / (2 * a)) x)) ≤
      ENNReal.ofReal (36 * a) * ∫⁻ p, F p ∂(muPlus a) := by
  have ha2 : 2 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hmu_eq : ∫⁻ p, F p ∂(muPlus a) = (∫⁻ p, F p ∂(nuV a)) + ∫⁻ p, F p ∂(narainBeff a) := by
    unfold muPlus
    exact lintegral_add_measure F (nuV a) (narainBeff a)
  by_cases hzero : j' = 0 ∧ rL = 0 ∧ rR = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hzero
    simp only [Nat.cast_zero, add_zero, zero_div]
    set b0 : ℝ := 1 / Real.sqrt (2 * a) with hb0_def
    have hb0_pos : 0 < b0 := by dsimp [b0]; positivity
    rw [lintegral_Ioi_split hb0_pos]
    have h1 : ∫⁻ x in Ioo (0 : ℝ) b0,
        F (2 * a * x ^ 2, 2 * a * x ^ 2) *
          ENNReal.ofReal (slitW 0 x * Real.exp (12 * a * spinL 0 x)) ≤
        ENNReal.ofReal (36 * a) * ∫⁻ p, F p ∂(narainBeff a) := by
      refine (slit_origin_beff_le ha hF).trans ?_
      have h8le : 8 / a ≤ 36 * a := by
        rw [div_le_iff₀ ha0]; nlinarith
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h8le) _
    have h2 : ∫⁻ x in Ioi b0,
        F (2 * a * x ^ 2, 2 * a * x ^ 2) *
          ENNReal.ofReal (slitW 0 x * Real.exp (12 * a * spinL 0 x)) ≤
        ENNReal.ofReal (36 * a) * ∫⁻ p, F p ∂(nuV a) := by
      have hmax : ∀ x : ℝ, b0 < x →
          1 ≤ 2 * a * x ^ 2 + ((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) ∨
          1 ≤ 2 * a * x ^ 2 + ((0 : ℕ) : ℝ) := by
        intro x hx
        left
        simp only [Nat.cast_zero, add_zero]
        have hsq2a : 0 < Real.sqrt (2 * a) := Real.sqrt_pos.mpr (by positivity)
        have h1 : 1 < x * Real.sqrt (2 * a) := (div_lt_iff₀ hsq2a).mp hx
        have h2 : 1 ^ 2 < (x * Real.sqrt (2 * a)) ^ 2 :=
          pow_lt_pow_left₀ h1 zero_le_one (by norm_num)
        rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
        linarith
      simpa only [Nat.cast_zero, add_zero, zero_div] using
        slit_single_row_nuV_le ha2 hrL hrR hb0_pos.le hmax hF
    rw [hmu_eq, mul_add]
    calc (∫⁻ x in Ioo (0 : ℝ) b0, _) + (∫⁻ x in Ioi b0, _)
        ≤ ENNReal.ofReal (36 * a) * ∫⁻ p, F p ∂(narainBeff a) +
            ENNReal.ofReal (36 * a) * ∫⁻ p, F p ∂(nuV a) := add_le_add h1 h2
      _ = ENNReal.ofReal (36 * a) * ∫⁻ p, F p ∂(nuV a) +
            ENNReal.ofReal (36 * a) * ∫⁻ p, F p ∂(narainBeff a) := add_comm _ _
  · have hmax : ∀ x : ℝ, (0 : ℝ) < x →
        1 ≤ 2 * a * x ^ 2 + (j' : ℝ) + (rL : ℝ) ∨ 1 ≤ 2 * a * x ^ 2 + (rR : ℝ) := by
      intro x hx
      have h2ax : 0 ≤ 2 * a * x ^ 2 := by positivity
      by_cases hj : j' ≠ 0
      · left
        have : (1 : ℝ) ≤ (j' : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
        linarith [Nat.cast_nonneg (α := ℝ) rL]
      · push Not at hj
        by_cases hl : rL ≠ 0
        · left
          have : (1 : ℝ) ≤ (rL : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl
          linarith [Nat.cast_nonneg (α := ℝ) j']
        · push Not at hl
          have hr : rR ≠ 0 := fun h => hzero ⟨hj, hl, h⟩
          right
          have : (1 : ℝ) ≤ (rR : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
          linarith
    refine (slit_single_row_nuV_le ha2 hrL hrR le_rfl hmax hF).trans ?_
    rw [hmu_eq]
    exact mul_le_mul_right le_self_add _

/-! ### Section 3: Eight-term sum, reflection, and `eq:L19` (`spinnotes:L3`(1)) -/

lemma h8Shift_even (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ j' : ℕ) (x : ℝ) :
    h8Shift a Φ N μ j' (-x) = h8Shift a Φ N μ j' x := by
  unfold h8Shift
  rw [neg_sq]

lemma continuous_spinEvalT {a : ℝ} {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    Continuous (spinEvalT Φ) := by
  unfold spinEvalT
  exact hΦ.cont.comp
    ((Real.continuous_sqrt.comp (continuous_const.mul continuous_fst)).prodMk
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_snd)))

lemma continuous_h8Shift {a : ℝ} {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) (N μ j' : ℕ) :
    Continuous (h8Shift a Φ N μ j') := by
  have hc := continuous_spinEvalT hΦ
  have hterm : ∀ (cL cR : ℝ), Continuous (fun x : ℝ => spinEvalT Φ (2 * a * x ^ 2 + cL, 2 * a * x ^ 2 + cR)) :=
    fun cL cR => hc.comp (((continuous_const.mul (continuous_pow 2)).add continuous_const).prodMk
      ((continuous_const.mul (continuous_pow 2)).add continuous_const))
  have heq : h8Shift a Φ N μ j' = fun x : ℝ =>
      spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ), 2 * a * x ^ 2 + 0)
      - spinEvalT Φ (2 * a * x ^ 2 + ((j' : ℝ) + N), 2 * a * x ^ 2 + 0)
      - spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ), 2 * a * x ^ 2 + N)
      + spinEvalT Φ (2 * a * x ^ 2 + ((j' : ℝ) + N), 2 * a * x ^ 2 + N)
      - spinEvalT Φ (2 * a * x ^ 2 + ((j' : ℝ) + μ), 2 * a * x ^ 2 + μ)
      + spinEvalT Φ (2 * a * x ^ 2 + ((j' : ℝ) + μ + N), 2 * a * x ^ 2 + μ)
      + spinEvalT Φ (2 * a * x ^ 2 + ((j' : ℝ) + μ), 2 * a * x ^ 2 + ((μ : ℝ) + N))
      - spinEvalT Φ (2 * a * x ^ 2 + ((j' : ℝ) + μ + N), 2 * a * x ^ 2 + ((μ : ℝ) + N)) := by
    ext x
    rw [h8Shift_eq]
    simp only [add_zero, add_assoc]
  rw [heq]
  exact ((((((hterm _ _).sub (hterm _ _)).sub (hterm _ _)).add (hterm _ _)).sub
    (hterm _ _)).add (hterm _ _)).add (hterm _ _) |>.sub (hterm _ _)

/-- Even reflection of `lintegral` on `ℝ`: `∫⁻ x, g x = 2 * ∫⁻ x in Ioi 0, g x` when `g(-x) = g(x)`. -/
lemma lintegral_even_eq_two_mul_Ioi {g : ℝ → ENNReal} (hg_even : ∀ x : ℝ, g (-x) = g x) :
    ∫⁻ x : ℝ, g x = 2 * ∫⁻ x in Ioi (0 : ℝ), g x := by
  have hunion : (Set.univ : Set ℝ) = (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) ∪ {0} := by
    ext x
    simp only [mem_univ, mem_union, mem_Iio, mem_Ioi, mem_singleton_iff, true_iff]
    rcases lt_trichotomy x 0 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi (0 : ℝ)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_gt hx1 hx2
  have hae : (Set.univ : Set ℝ) =ᵐ[volume] (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) := by
    rw [hunion]
    exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr Real.volume_singleton)
  have hneg : ∫⁻ x in Iio (0 : ℝ), g x = ∫⁻ x in Ioi (0 : ℝ), g x := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' (Ioi (0 : ℝ)) = Iio (0 : ℝ) := by
      ext x; simp
    calc ∫⁻ x in Iio (0 : ℝ), g x
        = ∫⁻ x in Neg.neg ⁻¹' Ioi (0 : ℝ), g (-x) := by
            rw [hpre]; refine setLIntegral_congr_fun measurableSet_Iio fun x _ => (hg_even x).symm
      _ = ∫⁻ y in Ioi (0 : ℝ), g y :=
            hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding g (Ioi 0)
  rw [← setLIntegral_univ, setLIntegral_congr hae, lintegral_union measurableSet_Ioi hdisj,
    hneg, two_mul]

/-- Half-line `(0, ∞)` `lintegral` bound for `h8F` (`8 * 36 a = 288 a`). -/
lemma lintegral_Ioi_h8F_le {a : ℝ} (ha : 100 ≤ a) {N μ j' : ℕ} (hNμ : (N + μ : ℝ) ≤ a)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    ∫⁻ x in Ioi (0 : ℝ),
      ENNReal.ofReal (‖h8F a Φ N μ j' (x : ℂ)‖ *
        slitW ((j' : ℝ) / (2 * a)) x *
        Real.exp (12 * a * spinL ((j' : ℝ) / (2 * a)) x)) ≤
      ENNReal.ofReal (288 * a) * ∫⁻ p : ℝ × ℝ, ENNReal.ofReal |spinEvalT Φ p| ∂(muPlus a) := by
  have ha0 : 0 < a := by linarith
  let F : ℝ × ℝ → ENNReal := fun p => ENNReal.ofReal |spinEvalT Φ p|
  have hF : Measurable F :=
    ENNReal.measurable_ofReal.comp (measurable_abs.comp (continuous_spinEvalT hΦ).measurable)
  let W : ℝ → ℝ := fun x =>
    slitW ((j' : ℝ) / (2 * a)) x * Real.exp (12 * a * spinL ((j' : ℝ) / (2 * a)) x)
  have hW_nn : ∀ x : ℝ, 0 ≤ W x := fun x =>
    mul_nonneg (slitW_nonneg _ x) (Real.exp_pos _).le
  have hterm_meas : ∀ (rL rR : ℕ), Measurable (fun x : ℝ =>
      F (2 * a * x ^ 2 + (j' : ℝ) + (rL : ℝ), 2 * a * x ^ 2 + (rR : ℝ)) * ENNReal.ofReal (W x)) := by
    intro rL rR
    have h1 : Measurable (fun x : ℝ =>
        (2 * a * x ^ 2 + (j' : ℝ) + (rL : ℝ), 2 * a * x ^ 2 + (rR : ℝ))) := by fun_prop
    have h2 : Measurable (fun x : ℝ => ENNReal.ofReal (W x)) := by
      unfold W slitW spinL
      fun_prop
    exact (hF.comp h1).mul h2
  have h0_le : ((0 : ℕ) : ℝ) ≤ a := by simp; linarith
  have hN_le : (N : ℝ) ≤ a := by linarith [Nat.cast_nonneg (α := ℝ) μ]
  have hμ_le : (μ : ℝ) ≤ a := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hNμ_le : ((N + μ : ℕ) : ℝ) ≤ a := by push_cast; exact hNμ
  have hμN_le : ((μ + N : ℕ) : ℝ) ≤ a := by push_cast; linarith
  let T : ℕ → ℕ → ℝ → ENNReal := fun rL rR x =>
    F (2 * a * x ^ 2 + (j' : ℝ) + (rL : ℝ), 2 * a * x ^ 2 + (rR : ℝ)) * ENNReal.ofReal (W x)
  have hpt : ∀ x : ℝ,
      ENNReal.ofReal (‖h8F a Φ N μ j' (x : ℂ)‖ * W x) ≤
        T 0 0 x + T N 0 x + T 0 N x + T N N x +
        T μ μ x + T (μ + N) μ x + T μ (μ + N) x + T (μ + N) (μ + N) x := by
    intro x
    rw [h8F_eq_shift_real ha0 hΦ N μ j' x, Complex.norm_real, Real.norm_eq_abs]
    have htri : |h8Shift a Φ N μ j' x| ≤
        |spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + ((0 : ℕ) : ℝ), 2 * a * x ^ 2 + ((0 : ℕ) : ℝ))| +
        |spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + (N : ℝ), 2 * a * x ^ 2 + ((0 : ℕ) : ℝ))| +
        |spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + ((0 : ℕ) : ℝ), 2 * a * x ^ 2 + (N : ℝ))| +
        |spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + (N : ℝ), 2 * a * x ^ 2 + (N : ℝ))| +
        |spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + (μ : ℝ), 2 * a * x ^ 2 + (μ : ℝ))| +
        |spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + ((μ + N : ℕ) : ℝ), 2 * a * x ^ 2 + (μ : ℝ))| +
        |spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + (μ : ℝ), 2 * a * x ^ 2 + ((μ + N : ℕ) : ℝ))| +
        |spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + ((μ + N : ℕ) : ℝ), 2 * a * x ^ 2 + ((μ + N : ℕ) : ℝ))| := by
      rw [h8Shift_eq]
      simp only [Nat.cast_zero, add_zero, Nat.cast_add]
      have ha1 : ∀ a b : ℝ, |a - b| ≤ |a| + |b| := fun a b => abs_sub a b
      have ha2 : ∀ a b : ℝ, |a + b| ≤ |a| + |b| := fun a b => abs_add_le a b
      have heq1 : 2 * a * x ^ 2 + (j' : ℝ) + ((μ : ℝ) + (N : ℝ)) =
          2 * a * x ^ 2 + (j' : ℝ) + (μ : ℝ) + (N : ℝ) := by ring
      have heq2 : 2 * a * x ^ 2 + ((μ : ℝ) + (N : ℝ)) =
          2 * a * x ^ 2 + (μ : ℝ) + (N : ℝ) := by ring
      rw [heq1, heq2]
      linarith [ha1 (spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ), 2 * a * x ^ 2) -
          spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + (N : ℝ), 2 * a * x ^ 2) -
          spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ), 2 * a * x ^ 2 + (N : ℝ)) +
          spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + (N : ℝ), 2 * a * x ^ 2 + (N : ℝ)) -
          spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + (μ : ℝ), 2 * a * x ^ 2 + (μ : ℝ)) +
          spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + (μ : ℝ) + (N : ℝ), 2 * a * x ^ 2 + (μ : ℝ)) +
          spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + (μ : ℝ), 2 * a * x ^ 2 + (μ : ℝ) + (N : ℝ)))
          (spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + (μ : ℝ) + (N : ℝ), 2 * a * x ^ 2 + (μ : ℝ) + (N : ℝ))),
        ha2 (spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ), 2 * a * x ^ 2) -
          spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + (N : ℝ), 2 * a * x ^ 2) -
          spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ), 2 * a * x ^ 2 + (N : ℝ)) +
          spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + (N : ℝ), 2 * a * x ^ 2 + (N : ℝ)) -
          spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + (μ : ℝ), 2 * a * x ^ 2 + (μ : ℝ)) +
          spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + (μ : ℝ) + (N : ℝ), 2 * a * x ^ 2 + (μ : ℝ)))
          (spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + (μ : ℝ), 2 * a * x ^ 2 + (μ : ℝ) + (N : ℝ))),
        ha2 (spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ), 2 * a * x ^ 2) -
          spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + (N : ℝ), 2 * a * x ^ 2) -
          spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ), 2 * a * x ^ 2 + (N : ℝ)) +
          spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + (N : ℝ), 2 * a * x ^ 2 + (N : ℝ)) -
          spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + (μ : ℝ), 2 * a * x ^ 2 + (μ : ℝ)))
          (spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + (μ : ℝ) + (N : ℝ), 2 * a * x ^ 2 + (μ : ℝ))),
        ha1 (spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ), 2 * a * x ^ 2) -
          spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + (N : ℝ), 2 * a * x ^ 2) -
          spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ), 2 * a * x ^ 2 + (N : ℝ)) +
          spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + (N : ℝ), 2 * a * x ^ 2 + (N : ℝ)))
          (spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + (μ : ℝ), 2 * a * x ^ 2 + (μ : ℝ))),
        ha2 (spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ), 2 * a * x ^ 2) -
          spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + (N : ℝ), 2 * a * x ^ 2) -
          spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ), 2 * a * x ^ 2 + (N : ℝ)))
          (spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + (N : ℝ), 2 * a * x ^ 2 + (N : ℝ))),
        ha1 (spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ), 2 * a * x ^ 2) -
          spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + (N : ℝ), 2 * a * x ^ 2))
          (spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ), 2 * a * x ^ 2 + (N : ℝ))),
        ha1 (spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ), 2 * a * x ^ 2))
          (spinEvalT Φ (2 * a * x ^ 2 + (j' : ℝ) + (N : ℝ), 2 * a * x ^ 2))]
    have hmul : |h8Shift a Φ N μ j' x| * W x ≤ _ := mul_le_mul_of_nonneg_right htri (hW_nn x)
    refine (ENNReal.ofReal_le_ofReal hmul).trans ?_
    have hWx : 0 ≤ W x := hW_nn x
    simp only [add_mul, T, F]
    repeat rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    repeat rw [ENNReal.ofReal_mul (abs_nonneg _)]
  have hb : ∀ (rL rR : ℕ), (rL : ℝ) ≤ a → (rR : ℝ) ≤ a →
      ∫⁻ x in Ioi (0 : ℝ), T rL rR x ≤
        ENNReal.ofReal (36 * a) * ∫⁻ p : ℝ × ℝ, F p ∂(muPlus a) :=
    fun rL rR hrL hrR => slit_single_term_muPlus_le ha hrL hrR hF
  have h1 := hb 0 0 h0_le h0_le
  have h2 := hb N 0 hN_le h0_le
  have h3 := hb 0 N h0_le hN_le
  have h4 := hb N N hN_le hN_le
  have h5 := hb μ μ hμ_le hμ_le
  have h6 := hb (μ + N) μ hμN_le hμ_le
  have h7 := hb μ (μ + N) hμ_le hμN_le
  have h8 := hb (μ + N) (μ + N) hμN_le hμN_le
  have hsum_le :
      ∫⁻ x in Ioi (0 : ℝ),
        (T 0 0 x + T N 0 x + T 0 N x + T N N x +
         T μ μ x + T (μ + N) μ x + T μ (μ + N) x + T (μ + N) (μ + N) x) ≤
      (∫⁻ x in Ioi (0 : ℝ), T 0 0 x) + (∫⁻ x in Ioi (0 : ℝ), T N 0 x) +
      (∫⁻ x in Ioi (0 : ℝ), T 0 N x) + (∫⁻ x in Ioi (0 : ℝ), T N N x) +
      (∫⁻ x in Ioi (0 : ℝ), T μ μ x) + (∫⁻ x in Ioi (0 : ℝ), T (μ + N) μ x) +
      (∫⁻ x in Ioi (0 : ℝ), T μ (μ + N) x) + (∫⁻ x in Ioi (0 : ℝ), T (μ + N) (μ + N) x) := by
    have hm := hterm_meas
    repeat rw [lintegral_add_left (by fun_prop)]
  set M : ENNReal := ∫⁻ p : ℝ × ℝ, F p ∂(muPlus a)
  calc ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (‖h8F a Φ N μ j' (x : ℂ)‖ *
          slitW ((j' : ℝ) / (2 * a)) x * Real.exp (12 * a * spinL ((j' : ℝ) / (2 * a)) x))
      = ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (‖h8F a Φ N μ j' (x : ℂ)‖ * W x) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
          dsimp [W]; rw [mul_assoc]
    _ ≤ ∫⁻ x in Ioi (0 : ℝ),
          (T 0 0 x + T N 0 x + T 0 N x + T N N x +
           T μ μ x + T (μ + N) μ x + T μ (μ + N) x + T (μ + N) (μ + N) x) :=
          lintegral_mono hpt
    _ ≤ (∫⁻ x in Ioi (0 : ℝ), T 0 0 x) + (∫⁻ x in Ioi (0 : ℝ), T N 0 x) +
        (∫⁻ x in Ioi (0 : ℝ), T 0 N x) + (∫⁻ x in Ioi (0 : ℝ), T N N x) +
        (∫⁻ x in Ioi (0 : ℝ), T μ μ x) + (∫⁻ x in Ioi (0 : ℝ), T (μ + N) μ x) +
        (∫⁻ x in Ioi (0 : ℝ), T μ (μ + N) x) + (∫⁻ x in Ioi (0 : ℝ), T (μ + N) (μ + N) x) :=
          hsum_le
    _ ≤ ENNReal.ofReal (36 * a) * M + ENNReal.ofReal (36 * a) * M +
        ENNReal.ofReal (36 * a) * M + ENNReal.ofReal (36 * a) * M +
        ENNReal.ofReal (36 * a) * M + ENNReal.ofReal (36 * a) * M +
        ENNReal.ofReal (36 * a) * M + ENNReal.ofReal (36 * a) * M := by
          gcongr
    _ = ENNReal.ofReal (288 * a) * M := by
          have h8eq : ENNReal.ofReal (36 * a) + ENNReal.ofReal (36 * a) +
              ENNReal.ofReal (36 * a) + ENNReal.ofReal (36 * a) +
              ENNReal.ofReal (36 * a) + ENNReal.ofReal (36 * a) +
              ENNReal.ofReal (36 * a) + ENNReal.ofReal (36 * a) = ENNReal.ofReal (288 * a) := by
            repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
          rw [← h8eq]
          ring

/-- **`eq:L19` (`spinnotes:L3`(1))**: global two-sided weighted slit `L¹` bound for
`H^{(8, N, μ)}_{Φ, j'}` on `ℝ`. There is an absolute constant `C > 0` such that for all
`a ≥ 100`, all `N, μ, j' : ℕ` with `N + μ ≤ a`, and every `Φ ∈ SpinTestClass a`:
1. `x ↦ ‖h8F a Φ N μ j' x‖ * slitW (j'/(2a)) x * exp(12 a spinL (j'/(2a)) x)` is integrable on `ℝ`;
2. its `L¹` norm is at most `C * a * ∫ p, |spinEvalT Φ p| ∂(muPlus a)`. -/
theorem spinZ_eqL19 : ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ}, 100 ≤ a →
    ∀ {N μ j' : ℕ}, (N + μ : ℝ) ≤ a → ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
    Integrable (fun x : ℝ => ‖h8F a Φ N μ j' (x : ℂ)‖ *
      slitW ((j' : ℝ) / (2 * a)) x *
      Real.exp (12 * a * spinL ((j' : ℝ) / (2 * a)) x)) ∧
    ∫ x : ℝ, ‖h8F a Φ N μ j' (x : ℂ)‖ *
      slitW ((j' : ℝ) / (2 * a)) x *
      Real.exp (12 * a * spinL ((j' : ℝ) / (2 * a)) x) ≤
      C * a * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  refine ⟨576, by norm_num, fun {a} ha {N μ j'} hNμ {Φ} hΦ => ?_⟩
  have ha0 : 0 < a := by linarith
  have ha2 : 2 ≤ a := by linarith
  let g : ℝ → ℝ := fun x =>
    ‖h8F a Φ N μ j' (x : ℂ)‖ * slitW ((j' : ℝ) / (2 * a)) x *
      Real.exp (12 * a * spinL ((j' : ℝ) / (2 * a)) x)
  have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (slitW_nonneg _ x)) (Real.exp_pos _).le
  have hg_cont : Continuous g := by
    have heq : g = fun x : ℝ => |h8Shift a Φ N μ j' x| * slitW ((j' : ℝ) / (2 * a)) x *
        Real.exp (12 * a * spinL ((j' : ℝ) / (2 * a)) x) := by
      ext x
      dsimp [g]
      rw [h8F_eq_shift_real ha0 hΦ N μ j' x, Complex.norm_real, Real.norm_eq_abs]
    rw [heq]
    have h1 : Continuous (fun x : ℝ => |h8Shift a Φ N μ j' x|) :=
      (continuous_h8Shift hΦ N μ j').abs
    have h2 : Continuous (slitW ((j' : ℝ) / (2 * a))) := by
      unfold slitW
      refine (continuous_const.min (continuous_pow 2)).div ?_ fun x => by positivity
      exact (continuous_const.add continuous_abs).add continuous_const
    have h3 : Continuous (fun x : ℝ => Real.exp (12 * a * spinL ((j' : ℝ) / (2 * a)) x)) := by
      unfold spinL; fun_prop
    exact (h1.mul h2).mul h3
  have hg_even : ∀ x : ℝ, ENNReal.ofReal (g (-x)) = ENNReal.ofReal (g x) := by
    intro x
    congr 1
    dsimp [g]
    rw [h8F_eq_shift_real ha0 hΦ N μ j' (-x), h8F_eq_shift_real ha0 hΦ N μ j' x,
      h8Shift_even, slitW_even, spinL_even]
  obtain ⟨_, _, hL0b⟩ := spinZ_L0b_part1 ha2
  obtain ⟨_, hmu_abs_int, _⟩ := hL0b hΦ
  have hM_nn : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
    integral_nonneg fun _ => abs_nonneg _
  have hM_eq : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal |spinEvalT Φ p| ∂(muPlus a) =
      ENNReal.ofReal (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) :=
    (ofReal_integral_eq_lintegral_ofReal hmu_abs_int (Filter.Eventually.of_forall fun _ => abs_nonneg _)).symm
  have hlint_le : ∫⁻ x : ℝ, ENNReal.ofReal (g x) ≤
      ENNReal.ofReal (576 * a * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
    calc ∫⁻ x : ℝ, ENNReal.ofReal (g x)
        = 2 * ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (g x) := lintegral_even_eq_two_mul_Ioi hg_even
      _ ≤ 2 * (ENNReal.ofReal (288 * a) *
            ∫⁻ p : ℝ × ℝ, ENNReal.ofReal |spinEvalT Φ p| ∂(muPlus a)) :=
          mul_le_mul_right (lintegral_Ioi_h8F_le ha hNμ hΦ) _
      _ = ENNReal.ofReal (576 * a) *
            ENNReal.ofReal (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
          rw [hM_eq, ← mul_assoc]
          congr 1
          have h2 : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
          rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
      _ = ENNReal.ofReal (576 * a * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
  have hfin : ∫⁻ x : ℝ, ‖g x‖ₑ < ⊤ := by
    have heq : (fun x : ℝ => ‖g x‖ₑ) = fun x => ENNReal.ofReal (g x) := by
      ext x
      rw [Real.eNorm_eq_ofReal (hg_nn x)]
    rw [heq]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  have hInt : Integrable g := ⟨hg_cont.aestronglyMeasurable, hfin⟩
  refine ⟨hInt, ?_⟩
  have hboch : ENNReal.ofReal (∫ x : ℝ, g x) ≤
      ENNReal.ofReal (576 * a * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall hg_nn)]
    exact hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hboch

/-! ### Section 4: `isl:eq-F29` (`isl:F4`) from `eq:L19`, without any `c₀` condition -/

/-- Weight comparison for `isl:eq-F29`: when `j / (2a) ≤ 1` and `a > 0`,
`slitW0 x ≤ 2 * (1 + √(ℓ / a)) * slitW ((j + ℓ) / (2a)) x` for every `x : ℝ`. -/
lemma slitW0_le_slitW_shift {a : ℝ} (ha : 0 < a) (x : ℝ) {j ℓ : ℕ}
    (hΔ : (j : ℝ) / (2 * a) ≤ 1) :
    slitW0 x ≤ 2 * (1 + Real.sqrt ((ℓ : ℝ) / a)) * slitW (((j + ℓ : ℕ) : ℝ) / (2 * a)) x := by
  have hj_nn : 0 ≤ (j : ℝ) / (2 * a) := by positivity
  have hℓ_nn : 0 ≤ (ℓ : ℝ) / (2 * a) := by positivity
  have hsqrt_le : Real.sqrt (((j + ℓ : ℕ) : ℝ) / (2 * a)) ≤ 1 + Real.sqrt ((ℓ : ℝ) / a) := by
    have hsplit : ((j + ℓ : ℕ) : ℝ) / (2 * a) = (j : ℝ) / (2 * a) + (ℓ : ℝ) / (2 * a) := by
      push_cast; ring
    rw [hsplit]
    have hadd : Real.sqrt ((j : ℝ) / (2 * a) + (ℓ : ℝ) / (2 * a)) ≤
        Real.sqrt ((j : ℝ) / (2 * a)) + Real.sqrt ((ℓ : ℝ) / (2 * a)) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsq1 : Real.sqrt ((j : ℝ) / (2 * a)) ^ 2 = (j : ℝ) / (2 * a) := Real.sq_sqrt hj_nn
      have hsq2 : Real.sqrt ((ℓ : ℝ) / (2 * a)) ^ 2 = (ℓ : ℝ) / (2 * a) := Real.sq_sqrt hℓ_nn
      have hprod : 0 ≤ Real.sqrt ((j : ℝ) / (2 * a)) * Real.sqrt ((ℓ : ℝ) / (2 * a)) := by positivity
      nlinarith
    have h1 : Real.sqrt ((j : ℝ) / (2 * a)) ≤ 1 := by
      rw [Real.sqrt_le_one]; exact hΔ
    have h2 : Real.sqrt ((ℓ : ℝ) / (2 * a)) ≤ Real.sqrt ((ℓ : ℝ) / a) := by
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_div_iff₀ (by positivity) ha]
      nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
    linarith
  have hden1 : 0 < 1 + |x| := by positivity
  have hden2 : 0 < 1 + |x| + Real.sqrt (((j + ℓ : ℕ) : ℝ) / (2 * a)) := by positivity
  have hratio : 1 + |x| + Real.sqrt (((j + ℓ : ℕ) : ℝ) / (2 * a)) ≤
      2 * (1 + Real.sqrt ((ℓ : ℝ) / a)) * (1 + |x|) := by
    have hs_nn : 0 ≤ Real.sqrt ((ℓ : ℝ) / a) := Real.sqrt_nonneg _
    have hx_abs : 0 ≤ |x| := abs_nonneg x
    nlinarith
  unfold slitW0 slitW
  rw [mul_div_assoc', le_div_iff₀ hden2, div_mul_eq_mul_div, div_le_iff₀ hden1]
  have hmin_nn : 0 ≤ min 1 (x ^ 2) := le_min zero_le_one (sq_nonneg x)
  calc min 1 (x ^ 2) * (1 + |x| + Real.sqrt (((j + ℓ : ℕ) : ℝ) / (2 * a)))
      ≤ min 1 (x ^ 2) * (2 * (1 + Real.sqrt ((ℓ : ℝ) / a)) * (1 + |x|)) :=
        mul_le_mul_of_nonneg_left hratio hmin_nn
    _ = 2 * (1 + Real.sqrt ((ℓ : ℝ) / a)) * min 1 (x ^ 2) * (1 + |x|) := by ring

/-- **`isl:eq-F29` (`isl:F4`)**: weighted slit `L¹` bound for `H^{(8, N, μ)}_{Φ, j + ℓ}` on
`(b_t, ∞)` (`b_t ≥ 0`), derived directly from `spinZ_eqL19` without any `c₀` lower-bound
condition. There is an absolute constant `C > 0` such that for all `a ≥ 100`, all `N, μ, j, ℓ : ℕ`
with `N + μ ≤ a` and `Δ = j / (2a) ≤ 1`, all `b_t ≥ 0`, and every `Φ ∈ SpinTestClass a`:
`∫ x in Ioi b_t, ‖h8F a Φ N μ (j + ℓ) x‖ * slitW0 x * exp(4 π a (√(x² + j/(2a) + ℓ/(2a)) + x)) ≤ C a (1 + √(ℓ/a)) M[Φ]`. -/
theorem spinZ_eqF29 : ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ}, 100 ≤ a →
    ∀ {N μ j ℓ : ℕ}, (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) ≤ 1 →
    ∀ {bt : ℝ}, 0 ≤ bt → ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
    let B : ℝ → ℝ := fun x => x ^ 2 + (j : ℝ) / (2 * a) + (ℓ : ℝ) / (2 * a)
    IntegrableOn (fun x : ℝ => ‖h8F a Φ N μ (j + ℓ) (x : ℂ)‖ * slitW0 x *
      Real.exp (4 * π * a * (Real.sqrt (B x) + x))) (Ioi bt) ∧
    ∫ x in Ioi bt, ‖h8F a Φ N μ (j + ℓ) (x : ℂ)‖ * slitW0 x *
      Real.exp (4 * π * a * (Real.sqrt (B x) + x)) ≤
      C * a * (1 + Real.sqrt ((ℓ : ℝ) / a)) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C0, hC0_pos, hL19⟩ := spinZ_eqL19
  refine ⟨2 * C0, by positivity, fun {a} ha {N μ j ℓ} hNμ hΔ {bt} hbt {Φ} hΦ => ?_⟩
  intro B
  have ha0 : 0 < a := by linarith
  obtain ⟨hInt_L19, hBnd_L19⟩ := hL19 ha hNμ (j' := j + ℓ) hΦ
  let K : ℝ := 2 * (1 + Real.sqrt ((ℓ : ℝ) / a))
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let fF29 : ℝ → ℝ := fun x =>
    ‖h8F a Φ N μ (j + ℓ) (x : ℂ)‖ * slitW0 x * Real.exp (4 * π * a * (Real.sqrt (B x) + x))
  let fL19 : ℝ → ℝ := fun x =>
    ‖h8F a Φ N μ (j + ℓ) (x : ℂ)‖ * slitW (((j + ℓ : ℕ) : ℝ) / (2 * a)) x *
      Real.exp (12 * a * spinL (((j + ℓ : ℕ) : ℝ) / (2 * a)) x)
  have hfL19_nn : ∀ x : ℝ, 0 ≤ fL19 x := fun x =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (slitW_nonneg _ x)) (Real.exp_pos _).le
  have hfF29_cont : Continuous fF29 := by
    have heq : fF29 = fun x : ℝ => |h8Shift a Φ N μ (j + ℓ) x| * slitW0 x *
        Real.exp (4 * π * a * (Real.sqrt (B x) + x)) := by
      ext x
      dsimp [fF29]
      rw [h8F_eq_shift_real ha0 hΦ N μ (j + ℓ) x, Complex.norm_real, Real.norm_eq_abs]
    rw [heq]
    have h1 : Continuous (fun x : ℝ => |h8Shift a Φ N μ (j + ℓ) x|) :=
      (continuous_h8Shift hΦ N μ (j + ℓ)).abs
    have h2 : Continuous slitW0 := by
      unfold slitW0
      exact (continuous_const.min (continuous_pow 2)).div (continuous_const.add continuous_abs)
        fun x => by positivity
    have h3 : Continuous (fun x : ℝ => Real.exp (4 * π * a * (Real.sqrt (B x) + x))) := by
      dsimp [B]; fun_prop
    exact (h1.mul h2).mul h3
  have hpt_le : ∀ x ∈ Ioi bt, fF29 x ≤ K * fL19 x := by
    intro x hx
    have hx0 : 0 ≤ x := (lt_of_le_of_lt hbt (mem_Ioi.mp hx)).le
    have hB_eq : B x = x ^ 2 + ((j + ℓ : ℕ) : ℝ) / (2 * a) := by
      dsimp [B]; push_cast; ring
    have hexp_eq : 4 * π * a * (Real.sqrt (B x) + x) =
        12 * a * spinL (((j + ℓ : ℕ) : ℝ) / (2 * a)) x := by
      rw [twelve_mul_spinL, abs_of_nonneg hx0, hB_eq]
    have hw := slitW0_le_slitW_shift (ℓ := ℓ) ha0 x hΔ
    dsimp [fF29, fL19]
    rw [hexp_eq]
    have h1 : ‖h8F a Φ N μ (j + ℓ) (x : ℂ)‖ * slitW0 x *
          Real.exp (12 * a * spinL (((j + ℓ : ℕ) : ℝ) / (2 * a)) x) ≤
        ‖h8F a Φ N μ (j + ℓ) (x : ℂ)‖ * (K * slitW (((j + ℓ : ℕ) : ℝ) / (2 * a)) x) *
          Real.exp (12 * a * spinL (((j + ℓ : ℕ) : ℝ) / (2 * a)) x) := by
      gcongr
    exact h1.trans_eq (by ring)
  have hInt_F29 : IntegrableOn fF29 (Ioi bt) := by
    refine (hInt_L19.const_mul K).integrableOn.mono' hfF29_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hnn : 0 ≤ fF29 x :=
      mul_nonneg (mul_nonneg (norm_nonneg _) (slitW0_nonneg x)) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hnn]
    exact hpt_le x hx
  refine ⟨hInt_F29, ?_⟩
  calc ∫ x in Ioi bt, fF29 x
      ≤ ∫ x in Ioi bt, K * fL19 x :=
        setIntegral_mono_on hInt_F29 (hInt_L19.const_mul K).integrableOn measurableSet_Ioi hpt_le
    _ ≤ ∫ x : ℝ, K * fL19 x :=
        setIntegral_le_integral (hInt_L19.const_mul K)
          (Filter.Eventually.of_forall fun x => mul_nonneg hK_pos.le (hfL19_nn x))
    _ = K * ∫ x : ℝ, fL19 x := integral_const_mul K fL19
    _ ≤ K * (C0 * a * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) :=
        mul_le_mul_of_nonneg_left hBnd_L19 hK_pos.le
    _ = 2 * C0 * a * (1 + Real.sqrt ((ℓ : ℝ) / a)) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
        dsimp [K]; ring

/-! ### Verification checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.slit_origin_beff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.slit_origin_beff_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.slit_single_term_muPlus_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.slit_single_term_muPlus_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL19

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqF29' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqF29

end FormalResearch.ModularBootstrap.Spin.SpinZ
