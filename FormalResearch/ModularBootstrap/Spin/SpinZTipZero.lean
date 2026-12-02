module

public import FormalResearch.ModularBootstrap.Spin.SpinZEnclosures

/-!
# SPIN-Z: `f_{kappa_*}(0) = 0` (`isl:eq-F21` at `Delta = 0`, `spinnotes:K4`(1))

At `Delta = 0` the integral in `isl:eq-F21` vanishes identically (its integrand is `1 - x/|x| = 0`),
so `12 C_1(b_t, 0) = (16/pi) log sinh(pi b_t)`; at the critical slope `kappa_* = 4 xi_*^2`,
`b_t = xi_*` and `sinh(pi xi_*) = 1`, so `f_{kappa_*}(0) = 0`.  This is the base point used by the
quadratic bound `k4a_quad` (`f'' < -117.6`).
-/

@[expose] public section

open Real MeasureTheory Set

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-- At `Delta = 0` the tip coefficient is `C_1(b, 0) = (4/(3 pi)) log sinh(pi b)` for `b > 0`. -/
theorem szC1_zero {bt : ℝ} (hbt : 0 < bt) :
    szC1 bt 0 = 4 / (3 * π) * Real.log (Real.sinh (π * bt)) := by
  unfold szC1
  have hint : ∀ s : ℝ,
      (1 - (Real.arsinh (Real.sinh (π * bt) * Real.cosh s) / π) /
        √((Real.arsinh (Real.sinh (π * bt) * Real.cosh s) / π) ^ 2 + 0)) = 0 := by
    intro s
    have hs : 0 < Real.sinh (π * bt) * Real.cosh s :=
      mul_pos (Real.sinh_pos_iff.2 (by positivity)) (Real.cosh_pos s)
    have hx : 0 < Real.arsinh (Real.sinh (π * bt) * Real.cosh s) / π :=
      div_pos (by rw [← Real.arsinh_zero]; exact Real.arsinh_strictMono hs) Real.pi_pos
    rw [add_zero, Real.sqrt_sq hx.le, div_self hx.ne', sub_self]
  have hint' : (fun s : ℝ => (1 - (Real.arsinh (Real.sinh (π * bt) * Real.cosh s) / π) /
        √((Real.arsinh (Real.sinh (π * bt) * Real.cosh s) / π) ^ 2 + 0))) = fun _ => 0 :=
    funext hint
  rw [hint']
  simp

/-- `12 C_1(xi_*, 0) = 0`: the base point of the small-`Delta` expansion at the critical slope. -/
theorem szF12_kappaStar_zero : szF12 kappaStar 0 = 0 := by
  have hbt : btOf kappaStar 0 = xiStar := by
    unfold btOf kappaStar
    have h : max 0 (4 * xiStar ^ 2 - 2 * 0) / 4 = xiStar ^ 2 := by
      rw [mul_zero, sub_zero, max_eq_right (by positivity)]; ring
    rw [h, Real.sqrt_sq xiStar_pos.le]
  unfold szF12
  rw [hbt, szC1_zero xiStar_pos, sinh_pi_mul_xiStar, Real.log_one]
  simp

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.szF12_kappaStar_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.szF12_kappaStar_zero

end FormalResearch.ModularBootstrap.Spin.SpinZ
