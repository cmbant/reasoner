module

public import Mathlib
public import FormalResearch.ModularBootstrap.Upper.Comb.Factors

/-!
# FIVE-U package E7, part 43: the `y`-derivative of the detuning discrepancy `deltaDetune`

With `s = sin²(π ε/2)` and `F_s(u) = (1 + s/sinh²u)/(1 - s/cosh²u)`, the explicit quotient of `blaschkePairQ_eq` gives
`deltaDetune χ ε y = log F_s(π(y-χ)/2) + log F_s(π(y+χ)/2)`.  `deltaDetune_hasDerivAt` differentiates it away from the
sites; `deltaDetune_deriv_bound`: for `0 ≤ y, χ`, `|y-χ| ≥ 1/10`, `|ε| ≤ 1/4`,
`|∂_y deltaDetune χ ε y| ≤ 12000 ε² e^{-π|y-χ|}`.  Class: proved.  (Not in Paper I.)
-/

@[expose] public section

open Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

/-- `d/du log F_s(u)`. -/
noncomputable def ddDetune (s u : ℝ) : ℝ :=
  -2 * s * (cosh u / (sinh u * (sinh u ^ 2 + s)) + sinh u / (cosh u * (cosh u ^ 2 - s)))

lemma sinh_sq_ge {t : ℝ} (ht : 1 / 7 ≤ t) : exp (2 * t) / 81 ≤ sinh t ^ 2 := by
  have h1 : 9 / 7 ≤ exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
  have hE : exp (2 * t) = exp t ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hinv : exp (-t) = (exp t)⁻¹ := Real.exp_neg t
  have hp : 0 < exp t := Real.exp_pos t
  have : sinh t ^ 2 = (exp (2 * t) - 1) ^ 2 / (4 * exp (2 * t)) := by
    rw [Real.sinh_eq, hinv, hE]
    field_simp
    ring
  rw [this, div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [h1]

lemma ddDetune_bound {s u : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) (hu : 1 / 7 ≤ |u|) :
    |ddDetune s u| ≤ 1500 * s * exp (-(2 * |u|)) := by
  set t := |u| with ht
  have hsh : 1 / 7 ≤ sinh t ∧ sinh t ≤ cosh t := by
    refine ⟨?_, ?_⟩
    · exact hu.trans (Real.self_le_sinh_iff.mpr (abs_nonneg u))
    · linarith [Real.cosh_sub_sinh t, Real.exp_pos (-t)]
  have hc1 : cosh t ≤ 8 * sinh t := by
    linarith [Real.cosh_sub_sinh t, Real.exp_neg t, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg u)), hsh.1]
  have hS := sinh_sq_ge hu
  have hspos : 0 < sinh t := by linarith [hsh.1]
  have hcpos : 0 < cosh t := by linarith [hsh.2]
  have hq : 1 / sinh t ^ 2 ≤ 81 * exp (-(2 * t)) := by
    rw [div_le_iff₀ (by positivity), Real.exp_neg]
    have : exp (2 * t) ≠ 0 := (Real.exp_pos _).ne'
    have h := hS
    rw [div_le_iff₀ (by norm_num)] at h
    field_simp
    nlinarith [h, Real.exp_pos (2 * t)]
  have hAbs : |sinh u| = sinh t := Real.abs_sinh u
  have hcu : cosh u = cosh t := (Real.cosh_abs u).symm
  have hA : |cosh u / (sinh u * (sinh u ^ 2 + s))| ≤ 648 * exp (-(2 * t)) := by
    rw [abs_div, abs_mul, hAbs, hcu, abs_of_pos hcpos, abs_of_nonneg (by positivity : 0 ≤ sinh u ^ 2 + s)]
    have e1 : sinh u ^ 2 = sinh t ^ 2 := by rw [← sq_abs, hAbs]
    rw [e1]
    have : cosh t / (sinh t * (sinh t ^ 2 + s)) ≤ 8 / sinh t ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hspos (by positivity)) (by positivity)]
      nlinarith [mul_pos hspos hspos, mul_nonneg hs0 hspos.le, mul_nonneg (mul_nonneg hs0 hspos.le) hspos.le]
    calc _ ≤ 8 / sinh t ^ 2 := this
      _ = 8 * (1 / sinh t ^ 2) := by ring
      _ ≤ 8 * (81 * exp (-(2 * t))) := by gcongr
      _ = 648 * exp (-(2 * t)) := by ring
  have hB : |sinh u / (cosh u * (cosh u ^ 2 - s))| ≤ 81 * exp (-(2 * t)) := by
    have hcs : 0 < cosh t ^ 2 - s := by nlinarith [Real.one_le_cosh t]
    rw [abs_div, abs_mul, hAbs, hcu, abs_of_pos hcpos]
    rw [abs_of_pos hcs]
    have : sinh t / (cosh t * (cosh t ^ 2 - s)) ≤ 1 / sinh t ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hcpos hcs) (by positivity)]
      nlinarith [Real.cosh_sq t, mul_pos hspos hspos, hsh.2, mul_pos hspos hcpos]
    linarith
  unfold ddDetune
  rw [abs_mul, show |(-2 * s)| = 2 * s by rw [abs_of_nonpos (by linarith)]; ring]
  have := abs_add_le (cosh u / (sinh u * (sinh u ^ 2 + s))) (sinh u / (cosh u * (cosh u ^ 2 - s)))
  have hq0 : 0 ≤ exp (-(2 * t)) := (Real.exp_pos _).le
  nlinarith [mul_nonneg hs0 hq0]

/-- `log F_s(u)`. -/
noncomputable def gDetune (s u : ℝ) : ℝ :=
  Real.log (1 + s / sinh u ^ 2) - Real.log (1 - s / cosh u ^ 2)

lemma one_sub_div_cosh_pos {s : ℝ} (hs : s < 1) (u : ℝ) : 0 < 1 - s / cosh u ^ 2 := by
  have h1 : 1 ≤ cosh u ^ 2 := by nlinarith [Real.one_le_cosh u]
  have : s / cosh u ^ 2 < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  linarith

lemma gDetune_hasDerivAt {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 1) {u : ℝ} (hu : sinh u ≠ 0) :
    HasDerivAt (gDetune s) (ddDetune s u) u := by
  have hsp : 0 < sinh u ^ 2 := by positivity
  have hcp : 0 < cosh u := Real.cosh_pos u
  have hcp2 : 0 < cosh u ^ 2 := by positivity
  have h1 : HasDerivAt (fun u => 1 + s / sinh u ^ 2)
      (0 + (0 * sinh u ^ 2 - s * (2 * sinh u * cosh u)) / (sinh u ^ 2) ^ 2) u := by
    have h2 : HasDerivAt (fun u => s / sinh u ^ 2)
        ((0 * sinh u ^ 2 - s * (2 * sinh u * cosh u)) / (sinh u ^ 2) ^ 2) u := by
      have hp : HasDerivAt (fun u => sinh u ^ 2) (2 * sinh u * cosh u) u := by
        simpa [mul_comm, mul_assoc] using (Real.hasDerivAt_sinh u).fun_pow 2
      exact (hasDerivAt_const u s).fun_div hp hsp.ne' |>.congr_deriv (by ring)
    exact (hasDerivAt_const u (1 : ℝ)).add h2
  have h3 : HasDerivAt (fun u => 1 - s / cosh u ^ 2)
      (0 - (0 * cosh u ^ 2 - s * (2 * cosh u * sinh u)) / (cosh u ^ 2) ^ 2) u := by
    have h2 : HasDerivAt (fun u => s / cosh u ^ 2)
        ((0 * cosh u ^ 2 - s * (2 * cosh u * sinh u)) / (cosh u ^ 2) ^ 2) u := by
      have hp : HasDerivAt (fun u => cosh u ^ 2) (2 * cosh u * sinh u) u := by
        simpa [mul_comm, mul_assoc] using (Real.hasDerivAt_cosh u).fun_pow 2
      exact (hasDerivAt_const u s).fun_div hp hcp2.ne' |>.congr_deriv (by ring)
    exact (hasDerivAt_const u (1 : ℝ)).sub h2
  have hpos1 : 1 + s / sinh u ^ 2 ≠ 0 := by positivity
  have hpos3 : 1 - s / cosh u ^ 2 ≠ 0 := (one_sub_div_cosh_pos hs u).ne'
  have := (h1.log hpos1).sub (h3.log hpos3)
  unfold gDetune
  refine this.congr_deriv ?_
  have hc2 : cosh u ^ 2 - s ≠ 0 := by
    have h := one_sub_div_cosh_pos hs u
    intro h0
    have : s = cosh u ^ 2 := by linarith
    rw [this, div_self hcp2.ne'] at h
    linarith
  unfold ddDetune
  have hss : sinh u ^ 2 + s ≠ 0 := by positivity
  field_simp
  ring

lemma sin_sq_eps_le {ε : ℝ} (hε : |ε| ≤ 1 / 4) :
    0 ≤ sin (π * ε / 2) ^ 2 ∧ sin (π * ε / 2) ^ 2 ≤ 5 / 2 * ε ^ 2 ∧ sin (π * ε / 2) ^ 2 ≤ 1 / 2 := by
  have h1 : sin (π * ε / 2) ^ 2 ≤ (π * ε / 2) ^ 2 := by
    have := Real.abs_sin_le_abs (x := π * ε / 2)
    have h2 := sq_le_sq' (by linarith [abs_nonneg (sin (π * ε / 2))]) this
    simpa [sq_abs] using h2
  have hπ : π ≤ 3.15 := Real.pi_lt_d2.le
  have hε2 : ε ^ 2 ≤ 1 / 16 := by nlinarith [abs_nonneg ε, sq_abs ε]
  have : (π * ε / 2) ^ 2 = π ^ 2 / 4 * ε ^ 2 := by ring
  have hp2 : π ^ 2 / 4 ≤ 5 / 2 := by nlinarith [Real.pi_pos]
  refine ⟨sq_nonneg _, ?_, ?_⟩
  · nlinarith [sq_nonneg ε]
  · nlinarith [sq_nonneg ε]

open FormalResearch.ModularBootstrap.Upper.Comb in
lemma deltaDetune_eq_sum {χ ε y : ℝ} (hε : |ε| ≤ 1 / 4) (ha : sinh (π * (y - χ) / 2) ≠ 0)
    (hb : sinh (π * (y + χ) / 2) ≠ 0) :
    deltaDetune χ ε y = gDetune (sin (π * ε / 2) ^ 2) (π * (y - χ) / 2) +
      gDetune (sin (π * ε / 2) ^ 2) (π * (y + χ) / 2) := by
  obtain ⟨hs0, -, hs⟩ := sin_sq_eps_le hε
  set s := sin (π * ε / 2) ^ 2 with hsdef
  have hs1 : s < 1 := by linarith
  set a := π * (y - χ) / 2
  set b := π * (y + χ) / 2
  have key : ∀ u : ℝ, sinh u ≠ 0 → (sinh u ^ 2 + s) / (cosh u ^ 2 - s) / tanh u ^ 2 =
      (1 + s / sinh u ^ 2) / (1 - s / cosh u ^ 2) := by
    intro u hu
    have hcp2 : 0 < cosh u ^ 2 := by positivity
    have hc2 : cosh u ^ 2 - s ≠ 0 := by
      have h := one_sub_div_cosh_pos hs1 u
      intro h0
      have : s = cosh u ^ 2 := by linarith
      rw [this, div_self hcp2.ne'] at h
      linarith
    have hcne : cosh u ≠ 0 := (Real.cosh_pos u).ne'
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  have hFa : 0 < (1 + s / sinh a ^ 2) / (1 - s / cosh a ^ 2) :=
    div_pos (by positivity) (one_sub_div_cosh_pos hs1 a)
  have hFb : 0 < (1 + s / sinh b ^ 2) / (1 - s / cosh b ^ 2) :=
    div_pos (by positivity) (one_sub_div_cosh_pos hs1 b)
  unfold deltaDetune
  rw [blaschkePairQ_eq]
  have : ((sinh a ^ 2 + s) / (cosh a ^ 2 - s) * ((sinh b ^ 2 + s) / (cosh b ^ 2 - s))) /
      (tanh a * tanh b) ^ 2 =
      ((1 + s / sinh a ^ 2) / (1 - s / cosh a ^ 2)) * ((1 + s / sinh b ^ 2) / (1 - s / cosh b ^ 2)) := by
    rw [← key a ha, ← key b hb, mul_pow]
    have : tanh a ≠ 0 := by
      rw [Real.tanh_eq_sinh_div_cosh]; exact div_ne_zero ha (Real.cosh_pos a).ne'
    have : tanh b ≠ 0 := by
      rw [Real.tanh_eq_sinh_div_cosh]; exact div_ne_zero hb (Real.cosh_pos b).ne'
    field_simp
  rw [this, Real.log_mul hFa.ne' hFb.ne', Real.log_div (by positivity) (one_sub_div_cosh_pos hs1 a).ne',
    Real.log_div (by positivity) (one_sub_div_cosh_pos hs1 b).ne']
  unfold gDetune
  ring

open FormalResearch.ModularBootstrap.Upper.Comb in
/-- **`y`-derivative of `deltaDetune`** away from the sites `y = ±χ`. -/
theorem deltaDetune_hasDerivAt {χ ε y : ℝ} (hy : 0 ≤ y) (hχ : 0 ≤ χ) (hne : y ≠ χ) (hε : |ε| ≤ 1 / 4) :
    HasDerivAt (deltaDetune χ ε)
      (π / 2 * (ddDetune (sin (π * ε / 2) ^ 2) (π * (y - χ) / 2) +
        ddDetune (sin (π * ε / 2) ^ 2) (π * (y + χ) / 2))) y := by
  obtain ⟨hs0, -, hs⟩ := sin_sq_eps_le hε
  have hpi := Real.pi_pos
  have hsa : sinh (π * (y - χ) / 2) ≠ 0 := by
    rw [Real.sinh_ne_zero]; have : y - χ ≠ 0 := sub_ne_zero.mpr hne
    positivity
  have hyχ : y + χ ≠ 0 := by
    intro h; apply hne; linarith
  have hsb : sinh (π * (y + χ) / 2) ≠ 0 := by
    rw [Real.sinh_ne_zero]; positivity
  have hca : ContinuousAt (fun y' : ℝ => sinh (π * (y' - χ) / 2)) y := by fun_prop
  have hcb : ContinuousAt (fun y' : ℝ => sinh (π * (y' + χ) / 2)) y := by fun_prop
  have hev : ∀ᶠ y' in nhds y, sinh (π * (y' - χ) / 2) ≠ 0 ∧ sinh (π * (y' + χ) / 2) ≠ 0 :=
    (hca.eventually_ne hsa).and (hcb.eventually_ne hsb)
  have hda : HasDerivAt (fun y' : ℝ => π * (y' - χ) / 2) (π / 2) y := by
    simpa using (((hasDerivAt_id y).sub_const χ).const_mul π).div_const 2
  have hdb : HasDerivAt (fun y' : ℝ => π * (y' + χ) / 2) (π / 2) y := by
    simpa using (((hasDerivAt_id y).add_const χ).const_mul π).div_const 2
  have h1 := (gDetune_hasDerivAt hs0 (by linarith) hsa).comp y hda
  have h2 := (gDetune_hasDerivAt hs0 (by linarith) hsb).comp y hdb
  have h3 := h1.add h2
  refine (h3.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [hev] with y' h'
  exact deltaDetune_eq_sum hε h'.1 h'.2

open FormalResearch.ModularBootstrap.Upper.Comb in
/-- **(a1)** For `0 ≤ y, χ`, `|y-χ| ≥ 1/10`, `|ε| ≤ 1/4`: `|∂_y deltaDetune χ ε y| ≤ 12000 ε² e^{-π|y-χ|}`. -/
theorem deltaDetune_deriv_bound {χ ε y : ℝ} (hy : 0 ≤ y) (hχ : 0 ≤ χ) (hd : 1 / 10 ≤ |y - χ|)
    (hε : |ε| ≤ 1 / 4) :
    |deriv (deltaDetune χ ε) y| ≤ 12000 * ε ^ 2 * exp (-(π * |y - χ|)) := by
  have hne : y ≠ χ := by
    intro h; rw [h, sub_self, abs_zero] at hd; norm_num at hd
  rw [(deltaDetune_hasDerivAt hy hχ hne hε).deriv]
  obtain ⟨hs0, hs52, hs⟩ := sin_sq_eps_le hε
  set s := sin (π * ε / 2) ^ 2
  have hpi := Real.pi_pos
  have hpi3 : 3 ≤ π := by linarith [Real.pi_gt_three]
  have ha : 1 / 7 ≤ |π * (y - χ) / 2| := by
    rw [abs_div, abs_mul, abs_of_pos hpi, abs_two]
    nlinarith
  have hb : |π * (y - χ) / 2| ≤ |π * (y + χ) / 2| := by
    rw [abs_div, abs_mul, abs_of_pos hpi, abs_div, abs_mul, abs_of_pos hpi, abs_two]
    have : |y - χ| ≤ |y + χ| := by
      rw [abs_of_nonneg (by linarith : 0 ≤ y + χ)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    gcongr
  have hb' : 1 / 7 ≤ |π * (y + χ) / 2| := ha.trans hb
  have e1 := ddDetune_bound hs0 hs ha
  have e2 := ddDetune_bound hs0 hs hb'
  have hexp : exp (-(2 * |π * (y + χ) / 2|)) ≤ exp (-(2 * |π * (y - χ) / 2|)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hab : 2 * |π * (y - χ) / 2| = π * |y - χ| := by
    rw [abs_div, abs_mul, abs_of_pos hpi, abs_two]; ring
  rw [hab] at e1 hexp
  rw [abs_mul, abs_of_pos (by positivity : 0 < π / 2)]
  have := abs_add_le (ddDetune s (π * (y - χ) / 2)) (ddDetune s (π * (y + χ) / 2))
  have hq0 : 0 ≤ exp (-(π * |y - χ|)) := (Real.exp_pos _).le
  have hpi4 : π ≤ 3.15 := Real.pi_lt_d2.le
  have hsq : s * exp (-(π * |y - χ|)) ≤ 5 / 2 * ε ^ 2 * exp (-(π * |y - χ|)) :=
    mul_le_mul_of_nonneg_right hs52 hq0
  have hsum : |ddDetune s (π * (y - χ) / 2) + ddDetune s (π * (y + χ) / 2)| ≤
      3000 * s * exp (-(π * |y - χ|)) := by
    have : 1500 * s * exp (-(2 * |π * (y + χ) / 2|)) ≤ 1500 * s * exp (-(π * |y - χ|)) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    linarith
  calc π / 2 * |ddDetune s (π * (y - χ) / 2) + ddDetune s (π * (y + χ) / 2)|
      ≤ π / 2 * (3000 * s * exp (-(π * |y - χ|))) := by gcongr
    _ ≤ 1.575 * (3000 * (5 / 2 * ε ^ 2 * exp (-(π * |y - χ|)))) := by
        have : 3000 * s * exp (-(π * |y - χ|)) ≤ 3000 * (5 / 2 * ε ^ 2 * exp (-(π * |y - χ|))) := by
          nlinarith
        have h0 : 0 ≤ 3000 * s * exp (-(π * |y - χ|)) := by positivity
        nlinarith
    _ ≤ 12000 * ε ^ 2 * exp (-(π * |y - χ|)) := by nlinarith [mul_nonneg (sq_nonneg ε) hq0]

lemma ddDetune_bound_small {s u : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) (hu0 : u ≠ 0) (hu : |u| ≤ 1 / 7) :
    |ddDetune s u| ≤ 10 * s / |u| ^ 3 := by
  set t := |u| with ht
  have htp : 0 < t := abs_pos.mpr hu0
  have hAbs : |sinh u| = sinh t := Real.abs_sinh u
  have hcu : cosh u = cosh t := (Real.cosh_abs u).symm
  have hspos : t ≤ sinh t := Real.self_le_sinh_iff.mpr htp.le
  have hcpos : 0 < cosh t := Real.cosh_pos t
  have hc3 : cosh t ≤ 3 := by
    have h1 : cosh t ≤ exp t := by
      rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -t ≤ t)]
    have h2 : exp t ≤ exp 1 := Real.exp_le_exp.mpr (by linarith)
    linarith [Real.exp_one_lt_d9]
  have hsh0 : 0 < sinh t := by linarith
  have ht3 : t ^ 3 ≤ sinh t ^ 3 := by gcongr
  have hA : |cosh u / (sinh u * (sinh u ^ 2 + s))| ≤ 3 / t ^ 3 := by
    rw [abs_div, abs_mul, hAbs, hcu, abs_of_pos hcpos, abs_of_nonneg (by positivity : 0 ≤ sinh u ^ 2 + s)]
    have e1 : sinh u ^ 2 = sinh t ^ 2 := by rw [← sq_abs, hAbs]
    rw [e1]
    have : cosh t / (sinh t * (sinh t ^ 2 + s)) ≤ 3 / sinh t ^ 3 := by
      rw [div_le_div_iff₀ (mul_pos hsh0 (by positivity)) (by positivity)]
      nlinarith [pow_pos hsh0 3, mul_nonneg hs0 hsh0.le, pow_pos hsh0 2]
    refine this.trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) ht3
  have hB : |sinh u / (cosh u * (cosh u ^ 2 - s))| ≤ 2 / t ^ 3 := by
    have hcs : 1 / 2 ≤ cosh t ^ 2 - s := by nlinarith [Real.one_le_cosh t]
    rw [abs_div, abs_mul, hAbs, hcu, abs_of_pos hcpos]
    rw [abs_of_pos (by linarith : 0 < cosh t ^ 2 - s)]
    have h1 : sinh t / (cosh t * (cosh t ^ 2 - s)) ≤ 2 := by
      rw [div_le_iff₀ (mul_pos hcpos (by linarith))]
      have : sinh t ≤ cosh t := by linarith [Real.cosh_sub_sinh t, Real.exp_pos (-t)]
      nlinarith [mul_pos hcpos hcpos]
    have h2 : (1 : ℝ) ≤ (t ^ 3)⁻¹ := by
      have : t ^ 3 ≤ 1 := pow_le_one₀ htp.le (by linarith)
      exact (one_le_inv₀ (by positivity)).mpr this
    calc _ ≤ 2 := h1
      _ = 2 * 1 := by ring
      _ ≤ 2 * (t ^ 3)⁻¹ := by gcongr
      _ = 2 / t ^ 3 := by ring
  unfold ddDetune
  rw [abs_mul, show |(-2 * s)| = 2 * s by rw [abs_of_nonpos (by linarith)]; ring]
  have := abs_add_le (cosh u / (sinh u * (sinh u ^ 2 + s))) (sinh u / (cosh u * (cosh u ^ 2 - s)))
  have : 2 * s * (|cosh u / (sinh u * (sinh u ^ 2 + s))| + |sinh u / (cosh u * (cosh u ^ 2 - s))|) ≤
      2 * s * (3 / t ^ 3 + 2 / t ^ 3) := by gcongr
  calc _ ≤ _ := mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ ≤ _ := this
    _ = 10 * s / t ^ 3 := by ring

lemma ddDetune_bound_gen {s u : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) (hu0 : u ≠ 0) :
    |ddDetune s u| ≤ 1500 * s * (1 / |u| ^ 3 + exp (-(2 * |u|))) := by
  have hq0 : 0 ≤ exp (-(2 * |u|)) := (Real.exp_pos _).le
  have hp : 0 ≤ 1 / |u| ^ 3 := by positivity
  rcases le_total (1 / 7) |u| with h | h
  · refine (ddDetune_bound hs0 hs h).trans ?_
    nlinarith [mul_nonneg hs0 hp, mul_nonneg hs0 hq0]
  · refine (ddDetune_bound_small hs0 hs hu0 h).trans ?_
    have : 10 * s / |u| ^ 3 = 10 * s * (1 / |u| ^ 3) := by ring
    rw [this]
    nlinarith [mul_nonneg hs0 hp, mul_nonneg hs0 hq0]

open FormalResearch.ModularBootstrap.Upper.Comb in
/-- **(a1, all separations)** For `0 ≤ y, χ`, `y ≠ χ`, `|ε| ≤ 1/4`:
`|∂_y deltaDetune χ ε y| ≤ 12000 ε² (|y-χ|⁻³ + e^{-π|y-χ|})`. -/
theorem deltaDetune_deriv_bound_gen {χ ε y : ℝ} (hy : 0 ≤ y) (hχ : 0 ≤ χ) (hne : y ≠ χ) (hε : |ε| ≤ 1 / 4) :
    |deriv (deltaDetune χ ε) y| ≤ 12000 * ε ^ 2 * (1 / |y - χ| ^ 3 + exp (-(π * |y - χ|))) := by
  rw [(deltaDetune_hasDerivAt hy hχ hne hε).deriv]
  obtain ⟨hs0, hs52, hs⟩ := sin_sq_eps_le hε
  set s := sin (π * ε / 2) ^ 2
  have hpi := Real.pi_pos
  have hpi3 : 3 ≤ π := by linarith [Real.pi_gt_three]
  have hpi4 : π ≤ 3.15 := Real.pi_lt_d2.le
  have hd : 0 < |y - χ| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hab : |π * (y - χ) / 2| = π * |y - χ| / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hpi, abs_two]
  have hbb : |π * (y + χ) / 2| = π * (y + χ) / 2 := abs_of_nonneg (by
    have : y + χ ≠ 0 := fun h => hne (by linarith)
    have : 0 ≤ y + χ := by linarith
    positivity)
  have hdb : |y - χ| ≤ y + χ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hbge : π * |y - χ| / 2 ≤ π * (y + χ) / 2 := by gcongr
  have ha0 : π * (y - χ) / 2 ≠ 0 := by
    have : y - χ ≠ 0 := sub_ne_zero.mpr hne
    positivity
  have hb0 : π * (y + χ) / 2 ≠ 0 := by
    have : 0 < π * (y + χ) / 2 := lt_of_lt_of_le (by positivity) hbge
    exact this.ne'
  have e1 := ddDetune_bound_gen hs0 hs ha0
  have e2 := ddDetune_bound_gen hs0 hs hb0
  rw [hab] at e1
  rw [hbb] at e2
  set m := π * |y - χ| / 2 with hm
  have hmp : 0 < m := by positivity
  have hcub : 1 / (π * (y + χ) / 2) ^ 3 ≤ 1 / m ^ 3 := by
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  have hex : exp (-(2 * (π * (y + χ) / 2))) ≤ exp (-(2 * m)) :=
    Real.exp_le_exp.mpr (by linarith)
  have e3 : |ddDetune s (π * (y + χ) / 2)| ≤ 1500 * s * (1 / m ^ 3 + exp (-(2 * m))) :=
    e2.trans (mul_le_mul_of_nonneg_left (add_le_add hcub hex) (by positivity))
  have hsum := (abs_add_le (ddDetune s (π * (y - χ) / 2)) (ddDetune s (π * (y + χ) / 2))).trans
    (add_le_add e1 e3)
  have hm3 : 1 / m ^ 3 = 8 / π ^ 3 * (1 / |y - χ| ^ 3) := by
    rw [hm]; field_simp; norm_num
  have hexm : exp (-(2 * m)) = exp (-(π * |y - χ|)) := by rw [hm]; ring_nf
  rw [hm3, hexm] at hsum
  have hp8 : 8 / π ^ 3 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hpi3 3
    linarith
  have hI : 0 ≤ 1 / |y - χ| ^ 3 := by positivity
  have hE : 0 ≤ exp (-(π * |y - χ|)) := (Real.exp_pos _).le
  have hmain : |ddDetune s (π * (y - χ) / 2) + ddDetune s (π * (y + χ) / 2)| ≤
      3000 * s * (1 / |y - χ| ^ 3 + exp (-(π * |y - χ|))) := by
    refine hsum.trans ?_
    have : 8 / π ^ 3 * (1 / |y - χ| ^ 3) ≤ 1 / |y - χ| ^ 3 := by
      nlinarith
    nlinarith [mul_nonneg hs0 hI, mul_nonneg hs0 hE]
  rw [abs_mul, abs_of_pos (by positivity : 0 < π / 2)]
  have hT : 0 ≤ 1 / |y - χ| ^ 3 + exp (-(π * |y - χ|)) := by positivity
  calc π / 2 * |ddDetune s (π * (y - χ) / 2) + ddDetune s (π * (y + χ) / 2)|
      ≤ π / 2 * (3000 * s * (1 / |y - χ| ^ 3 + exp (-(π * |y - χ|)))) := by gcongr
    _ ≤ 1.575 * (3000 * (5 / 2 * ε ^ 2) * (1 / |y - χ| ^ 3 + exp (-(π * |y - χ|)))) := by
        have h0 : 0 ≤ 3000 * s * (1 / |y - χ| ^ 3 + exp (-(π * |y - χ|))) := by positivity
        have : 3000 * s * (1 / |y - χ| ^ 3 + exp (-(π * |y - χ|))) ≤
            3000 * (5 / 2 * ε ^ 2) * (1 / |y - χ| ^ 3 + exp (-(π * |y - χ|))) := by gcongr
        nlinarith
    _ ≤ 12000 * ε ^ 2 * (1 / |y - χ| ^ 3 + exp (-(π * |y - χ|))) := by
        nlinarith [mul_nonneg (sq_nonneg ε) hT]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.deltaDetune_deriv_bound_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deltaDetune_deriv_bound_gen

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
