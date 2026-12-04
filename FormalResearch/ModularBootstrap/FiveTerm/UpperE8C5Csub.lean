module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperCsubHolo
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCsubRegOf
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Reg

/-!
# FIVE-U package E8, part 58: the signed factor `C^up_sub(χ̃_a)` (step C5.2d, `q_sub`)

* `csub_jets`: pointwise jets of `C^up_sub` on the open tip window `(ξ_*, ξ_* + r_0)` (`HasDerivAt` for `C`, `C'`, bounds `≤ C_b`), from `ecsubReg`;
* `signed_bounds`, `signed_hasDeriv`: Leibniz for `q = C(x(a)) H(a)` with `x` having `|x'| ≤ C_x/a`, `|x''| ≤ C_x/a²` and `H` carrying the
  bounds `|H| ≤ Z`, `|H'| ≤ Z_1/a`, `|H''| ≤ Z_2/a²` (`H` positive regular times `e^{-A}`; the sign of `C` is never used).
Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign

/-- **Jets of `D.CsubUp` on the open tip window.** -/
theorem csub_jetsOf (D : OuterStrip.UpperDatum) : ∃ r0 Cb : ℝ, 0 < r0 ∧ 0 ≤ Cb ∧ ∀ x : ℝ, xiStar < x → x < xiStar + r0 →
    HasDerivAt D.CsubUp (deriv D.CsubUp x) x ∧ HasDerivAt (deriv D.CsubUp) (deriv (deriv D.CsubUp) x) x ∧
      |D.CsubUp x| ≤ Cb ∧ |deriv D.CsubUp x| ≤ Cb ∧ |deriv (deriv D.CsubUp) x| ≤ Cb := by
  obtain ⟨r0, C, hr0, hC, hcd, hb⟩ := ecsubRegOf D
  refine ⟨r0, C, hr0, hC.le, fun x hx1 hx2 => ?_⟩
  have hxI : x ∈ Icc (xiStar - r0) (xiStar + r0) := ⟨by linarith, hx2.le⟩
  have hnhds : Icc (xiStar - r0) (xiStar + r0) ∈ nhds x := Icc_mem_nhds (by linarith) hx2
  have hcat : ContDiffAt ℝ 2 D.CsubUp x := (hcd x hxI).contDiffAt hnhds
  have hopen : IsOpen (Ioo (xiStar - r0) (xiStar + r0)) := isOpen_Ioo
  have hxo : x ∈ Ioo (xiStar - r0) (xiStar + r0) := ⟨by linarith, hx2⟩
  have hcdO : ContDiffOn ℝ 2 D.CsubUp (Ioo (xiStar - r0) (xiStar + r0)) :=
    (hcd.mono Ioo_subset_Icc_self)
  have hd1 : ContDiffOn ℝ 1 (deriv D.CsubUp) (Ioo (xiStar - r0) (xiStar + r0)) :=
    hcdO.deriv_of_isOpen hopen (by norm_num)
  have hdiff1 : DifferentiableAt ℝ D.CsubUp x := hcat.differentiableAt (by norm_num)
  have hdiff2 : DifferentiableAt ℝ (deriv D.CsubUp) x :=
    (hd1.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds hxo)
  obtain ⟨hb0, hb1, hb2⟩ := hb x hxI
  have e1 : derivWithin D.CsubUp (Icc (xiStar - r0) (xiStar + r0)) x = deriv D.CsubUp x :=
    derivWithin_of_mem_nhds hnhds
  have e2 : iteratedDerivWithin 2 D.CsubUp (Icc (xiStar - r0) (xiStar + r0)) x = deriv (deriv D.CsubUp) x := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith)) hcat hxI]
    simp [iteratedDeriv_succ]
  rw [e1] at hb1
  rw [e2] at hb2
  exact ⟨hdiff1.hasDerivAt, hdiff2.hasDerivAt, hb0, hb1, hb2⟩

/-- **Jets of `C^up_sub` on the open tip window.** -/
theorem csub_jets : ∃ r0 Cb : ℝ, 0 < r0 ∧ 0 ≤ Cb ∧ ∀ x : ℝ, xiStar < x → x < xiStar + r0 →
    HasDerivAt CsubUp (deriv CsubUp x) x ∧ HasDerivAt (deriv CsubUp) (deriv (deriv CsubUp) x) x ∧
      |CsubUp x| ≤ Cb ∧ |deriv CsubUp x| ≤ Cb ∧ |deriv (deriv CsubUp) x| ≤ Cb :=
  csub_jetsOf OuterStrip.virasoroUpperDatum

/-- **Pointwise Leibniz bounds for `q = C(x(a)) H(a)`.** -/
lemma signed_bounds {a Cb Cx Z Z1 Z2 Cs D1 D2 x1 x2 H H1 H2 : ℝ} (ha : 1 ≤ a) (hCb : 0 ≤ Cb) (hCx : 0 ≤ Cx)
    (hCs : |Cs| ≤ Cb) (hD1 : |D1| ≤ Cb) (hD2 : |D2| ≤ Cb) (hx1 : |x1| ≤ Cx / a) (hx2 : |x2| ≤ Cx / a ^ 2)
    (hH : |H| ≤ Z) (hH1 : |H1| ≤ Z1 / a) (hH2 : |H2| ≤ Z2 / a ^ 2) :
    |Cs * H| ≤ Cb * Z ∧ |D1 * x1 * H + Cs * H1| ≤ Cb * (Cx * Z + Z1) / a ∧
      |D2 * x1 ^ 2 * H + D1 * x2 * H + 2 * D1 * x1 * H1 + Cs * H2| ≤
        Cb * (Cx ^ 2 * Z + Cx * Z + 2 * Cx * Z1 + Z2) / a ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hx1' : 0 ≤ Cx / a := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul]; exact mul_le_mul hCs hH (abs_nonneg _) hCb
  · have t1 : |D1 * x1 * H| ≤ Cb * (Cx / a) * Z := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hD1 hx1 (abs_nonneg _) hCb) hH (abs_nonneg _) (by positivity)
    have t2 : |Cs * H1| ≤ Cb * (Z1 / a) := by
      rw [abs_mul]; exact mul_le_mul hCs hH1 (abs_nonneg _) hCb
    calc |D1 * x1 * H + Cs * H1| ≤ |D1 * x1 * H| + |Cs * H1| := abs_add_le _ _
      _ ≤ Cb * (Cx / a) * Z + Cb * (Z1 / a) := add_le_add t1 t2
      _ = Cb * (Cx * Z + Z1) / a := by field_simp
  · have t1 : |D2 * x1 ^ 2 * H| ≤ Cb * (Cx / a) ^ 2 * Z := by
      rw [abs_mul, abs_mul, abs_pow]
      exact mul_le_mul (mul_le_mul hD2 (pow_le_pow_left₀ (abs_nonneg _) hx1 2) (by positivity) hCb) hH
        (abs_nonneg _) (by positivity)
    have t2 : |D1 * x2 * H| ≤ Cb * (Cx / a ^ 2) * Z := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hD1 hx2 (abs_nonneg _) hCb) hH (abs_nonneg _) (by positivity)
    have t3 : |2 * D1 * x1 * H1| ≤ 2 * Cb * (Cx / a) * (Z1 / a) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hD1 (by norm_num)) hx1 (abs_nonneg _)
        (by positivity)) hH1 (abs_nonneg _) (by positivity)
    have t4 : |Cs * H2| ≤ Cb * (Z2 / a ^ 2) := by
      rw [abs_mul]; exact mul_le_mul hCs hH2 (abs_nonneg _) hCb
    have e : |D2 * x1 ^ 2 * H + D1 * x2 * H + 2 * D1 * x1 * H1 + Cs * H2| ≤
        |D2 * x1 ^ 2 * H| + |D1 * x2 * H| + |2 * D1 * x1 * H1| + |Cs * H2| := by
      calc _ ≤ |D2 * x1 ^ 2 * H + D1 * x2 * H + 2 * D1 * x1 * H1| + |Cs * H2| := abs_add_le _ _
        _ ≤ |D2 * x1 ^ 2 * H + D1 * x2 * H| + |2 * D1 * x1 * H1| + |Cs * H2| := by
            gcongr; exact abs_add_le _ _
        _ ≤ _ := by gcongr; exact abs_add_le _ _
    refine e.trans ?_
    calc _ ≤ Cb * (Cx / a) ^ 2 * Z + Cb * (Cx / a ^ 2) * Z + 2 * Cb * (Cx / a) * (Z1 / a) + Cb * (Z2 / a ^ 2) := by
          gcongr
      _ = _ := by field_simp

/-- **Derivatives of `q = C(x(a)) H(a)`.** -/
lemma signed_hasDeriv {x x1 x2 Cs D1 D2 H H1 H2 : ℝ → ℝ} {a : ℝ}
    (hx0 : HasDerivAt x (x1 a) a) (hx1 : HasDerivAt x1 (x2 a) a)
    (hC0 : HasDerivAt Cs (D1 (x a)) (x a)) (hC1 : HasDerivAt D1 (D2 (x a)) (x a))
    (hH0 : HasDerivAt H (H1 a) a) (hH1 : HasDerivAt H1 (H2 a) a) :
    HasDerivAt (fun a => Cs (x a) * H a) (D1 (x a) * x1 a * H a + Cs (x a) * H1 a) a ∧
      HasDerivAt (fun a => D1 (x a) * x1 a * H a + Cs (x a) * H1 a)
        (D2 (x a) * x1 a ^ 2 * H a + D1 (x a) * x2 a * H a + 2 * D1 (x a) * x1 a * H1 a + Cs (x a) * H2 a) a := by
  have hc : HasDerivAt (fun a => Cs (x a)) (D1 (x a) * x1 a) a := hC0.comp a hx0
  have hd : HasDerivAt (fun a => D1 (x a)) (D2 (x a) * x1 a) a := hC1.comp a hx0
  refine ⟨(hc.mul hH0).congr_deriv (by ring), ?_⟩
  have h1 : HasDerivAt (fun a => D1 (x a) * x1 a * H a)
      ((D2 (x a) * x1 a) * x1 a * H a + D1 (x a) * x2 a * H a + D1 (x a) * x1 a * H1 a) a :=
    (((hd.mul hx1).mul hH0).congr_deriv (by simp only [Pi.mul_apply]; ring))
  have h2 : HasDerivAt (fun a => Cs (x a) * H1 a)
      (D1 (x a) * x1 a * H1 a + Cs (x a) * H2 a) a := hc.mul hH1
  exact (h1.add h2).congr_deriv (by ring)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.csub_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms csub_jets

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.signed_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_bounds

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.signed_hasDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_hasDeriv

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
