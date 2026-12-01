module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Detuning
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Slit

/-! Detuning the subtracted slit dipole density at the tip. -/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowSlit

open OuterStrip UpperA5Detuning

noncomputable def slitDipoleAmplitude (δ y : ℝ) : ℝ :=
  (1 - y ^ 2) * ‖mEps δ (Complex.I * (y : ℂ))‖

noncomputable def slitDipoleJet (δ : ℝ) : ℝ := (2 * δ - δ ^ 2) / 4

/-- The detuning correction has no constant term and its quadratic jet is
explicit. The fourth-power modulus identity bounds the remainder directly. -/
theorem slit_dipole_quartic_remainder {δ y : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 4)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    |slitDipoleAmplitude δ y - (1 - y ^ 2) - slitDipoleJet δ * y ^ 2| ≤ 2 * δ * y ^ 4 := by
  let z := y ^ 2
  let k := 2 * δ - δ ^ 2
  let b := (1 - δ) ^ 2
  let H := k * z / (1 + b * z)
  let w := ‖mEps δ (Complex.I * (y : ℂ))‖
  have hz : 0 ≤ z := sq_nonneg _
  have hz1 : z ≤ 1 := by
    have hy0 := hy.1
    have hy1 := hy.2
    dsimp only [z]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy1.le) (by positivity : 0 ≤ 1 + y)]
  have hk : 0 ≤ k := by
    dsimp only [k]
    nlinarith only [mul_nonneg hδ.le (show 0 ≤ 2 - δ by linarith only [hδ1])]
  have hk2 : k ≤ 2 * δ := by dsimp only [k]; linarith only [sq_nonneg δ]
  have hb : 0 ≤ b := sq_nonneg _
  have hb1 : b ≤ 1 := by
    dsimp only [b]
    nlinarith only [mul_nonneg hδ.le (show 0 ≤ 2 - δ by linarith only [hδ1])]
  have hden : 1 ≤ 1 + b * z := le_add_of_nonneg_right (mul_nonneg hb hz)
  have hd0 : 0 < 1 + b * z := zero_lt_one.trans_le hden
  have hH0 : 0 ≤ H := div_nonneg (mul_nonneg hk hz) hd0.le
  have hH : H ≤ k * z := div_le_self (mul_nonneg hk hz) hden
  have hδ' : δ < 1 := by linarith only [hδ1]
  have hw : 1 ≤ w := one_le_norm_mEps_slit hy.1 hy.2 hδ hδ'
  have hw4 : w ^ 4 = 1 + H := by
    change ‖mEps δ (Complex.I * (y : ℂ))‖ ^ 4 = _
    rw [norm_mEps_slit_pow4 hy.1 hy.2 hδ hδ']
    dsimp only [H, b, k, z]
    field_simp [show 1 + (1 - δ) ^ 2 * y ^ 2 ≠ 0 by positivity]
    ring
  have hHmax : H ≤ 1 := hH.trans ((mul_le_mul_of_nonneg_right hk2 hz).trans
    ((mul_le_of_le_one_right (by positivity : 0 ≤ 2 * δ) hz1).trans (by linarith only [hδ1])))
  have hw2 : w ≤ 2 := by
    apply le_of_not_gt
    intro hgt
    have := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 2) (by decide : 4 ≠ 0)
    nlinarith only [this, hw4, hHmax]
  have hw10 : 0 ≤ w - 1 := sub_nonneg.mpr hw
  have hid : H / 4 - (w - 1) = (w - 1) ^ 2 * (w ^ 2 + 2 * w + 3) / 4 := by
    nlinarith only [hw4]
  have hfirst : w - 1 ≤ H / 4 := by
    have hw0 : 0 ≤ w := zero_le_one.trans hw
    have hnonneg : 0 ≤ (w - 1) ^ 2 * (w ^ 2 + 2 * w + 3) / 4 := by positivity
    linarith only [hid, hnonneg]
  have hfirst' : w - 1 ≤ δ * z / 2 := by
    have h := mul_le_mul_of_nonneg_right hk2 hz
    linarith only [hfirst, hH, h]
  have hquad : H / 4 - (w - 1) ≤ δ * z ^ 2 := by
    have hw0 : 0 ≤ w := zero_le_one.trans hw
    have hpoly : w ^ 2 + 2 * w + 3 ≤ 11 := by
      have hsq := pow_le_pow_left₀ hw0 hw2 2
      linarith only [hw2, hsq]
    have hsq := pow_le_pow_left₀ hw10 hfirst' 2
    have hδsq : δ ^ 2 ≤ δ := by nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hδ'.le)]
    rw [hid]
    calc
      _ ≤ (δ * z / 2) ^ 2 * 11 / 4 :=
        div_le_div_of_nonneg_right (mul_le_mul hsq hpoly (by positivity) (sq_nonneg _)) (by norm_num)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hδsq (sq_nonneg z)
        nlinarith only [h, mul_nonneg hδ.le (sq_nonneg z)]
  have hdenDiff : k * z - H ≤ 2 * δ * z ^ 2 := by
    have hfactor : k * z - H = (k * b * z ^ 2) / (1 + b * z) := by
      unfold H
      field_simp [hd0.ne']
      ring
    rw [hfactor]
    exact (div_le_self (by positivity) hden).trans
      (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hk hb1).trans hk2) (sq_nonneg z))
  have hneg : (1 - z) * (w - 1) - k / 4 * z ≤ 0 := by
    have hzW := mul_nonneg hz hw10
    linarith only [hfirst, hH, hzW]
  change |(1 - z) * w - (1 - z) - k / 4 * z| ≤ 2 * δ * y ^ 4
  rw [show (1 - z) * w - (1 - z) - k / 4 * z = (1 - z) * (w - 1) - k / 4 * z by ring,
    abs_of_nonpos hneg, show y ^ 4 = z ^ 2 by dsimp only [z]; ring]
  have hzW := mul_le_mul_of_nonneg_left hfirst' hz
  linarith only [hquad, hdenDiff, hzW]

/-- The difference of the slit dipole finite parts at the same positive
cutoff. The sole counterterm in the difference is the quadratic jet. -/
noncomputable def slitDipoleFinitePartDifference (δ s : ℝ) : ℝ :=
  -slitDipoleJet δ / s +
    ∫ y in Ioo (0 : ℝ) s, (slitDipoleAmplitude δ y - (1 - y ^ 2) - slitDipoleJet δ * y ^ 2) / y ^ 4 -
      (slitDipoleAmplitude δ y - (1 - y ^ 2))

/-- The finite-part subtraction makes the dipole error linear in detuning on
a window with a positive split cutoff. -/
theorem slit_dipole_finite_part_bound {δ s : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 4)
    (hs : 0 < s) (hs1 : s ≤ 1) :
    |slitDipoleFinitePartDifference δ s| ≤ δ / (2 * s) + 4 * δ := by
  have hjet : 0 ≤ slitDipoleJet δ := by
    unfold slitDipoleJet
    nlinarith only [mul_nonneg hδ.le (show 0 ≤ 2 - δ by linarith only [hδ1])]
  have hjet' : slitDipoleJet δ ≤ δ / 2 := by
    unfold slitDipoleJet
    linarith only [sq_nonneg δ]
  have hb (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) s) :
      |(slitDipoleAmplitude δ y - (1 - y ^ 2) - slitDipoleJet δ * y ^ 2) / y ^ 4 -
        (slitDipoleAmplitude δ y - (1 - y ^ 2))| ≤ 4 * δ := by
    have hy' : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans_le hs1⟩
    have hδ' : δ < 1 := by linarith only [hδ1]
    have hquad := slit_dipole_quartic_remainder hδ hδ1 hy'
    have hp : 0 < y ^ 4 := pow_pos hy.1 _
    have hnorm := norm_mEps_slit_near_one hy' hδ hδ'
    have hreg : |slitDipoleAmplitude δ y - (1 - y ^ 2)| ≤ 2 * δ := by
      have hy20 : 0 ≤ y ^ 2 := sq_nonneg _
      have hy2 : y ^ 2 ≤ 1 :=
        pow_le_pow_left₀ hy.1.le hy'.2.le 2 |>.trans_eq (by norm_num)
      have hfac : 0 ≤ (1 - y ^ 2) := sub_nonneg.mpr hy2
      unfold slitDipoleAmplitude
      rw [← mul_sub_one, abs_mul, abs_of_nonneg hfac]
      refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hy20])).trans ?_
      exact hnorm.trans (mul_le_of_le_one_right (by positivity) hy2)
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_of_pos hp]
    exact (add_le_add ((div_le_iff₀ hp).mpr hquad) hreg).trans_eq (by ring)
  have hconst : IntegrableOn (fun _ : ℝ => 4 * δ) (Ioo 0 s) :=
    integrableOn_const (measure_Ioo_lt_top.ne)
  have hi := MeasureTheory.norm_integral_le_of_norm_le hconst (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_eq_abs]
    exact hb y hy)
  rw [Real.norm_eq_abs, setIntegral_const, Real.volume_real_Ioo_of_le hs.le, sub_zero,
    smul_eq_mul] at hi
  unfold slitDipoleFinitePartDifference
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_neg, abs_of_nonneg hjet, abs_of_pos hs]
  refine add_le_add ?_ (hi.trans (by nlinarith only [mul_le_mul_of_nonneg_right hs1 (show 0 ≤ 4 * δ by positivity)]))
  exact (div_le_div_of_nonneg_right hjet' hs.le).trans_eq (by ring)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowSlit.slit_dipole_quartic_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slit_dipole_quartic_remainder

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowSlit.slit_dipole_finite_part_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slit_dipole_finite_part_bound

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowSlit
