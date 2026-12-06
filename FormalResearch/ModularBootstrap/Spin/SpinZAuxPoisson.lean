module

public import FormalResearch.ModularBootstrap.Spin.SpinZEnclosures

/-!
# SPIN-Z: the Poisson integral of the quadratic minorant `Q_b` and its endpoint minimum (`eq:K-aux2`)

Paper II `spinning_integer_exact_slope.tex`, Section K ("Auxiliary measure").  For `Q(v) = d0 + d2 v^2`:

* `auxPoissonG_eq_integral`: for `xi > 0`, `(2/pi) int_0^1 xi Q(v)/(xi^2 + v^2) dv = (2/pi)[d0 t + d2 xi (1 - xi t)]`,
  `t = arctan(1/xi)` (`eq:K-aux2`); `auxPoisson_eq_G`: this is `auxPoisson b xi` of `SpinZEnclosures`,
  including `P_b(0) = d_0`.
* `auxPoissonG_endpoint_min`: for `d2 >= 0` (so `Q` nondecreasing on `[0, 1]`) the minimum of `P` over
  `[0, X]` is attained at an endpoint.  The paper shows `(1 + xi^2) P'(xi)` is nonincreasing; here that
  is `arctan y >= 3y/(y^2 + 3)` (`arctan_ge_pade`) and the mean value theorem.
-/

@[expose] public section

open Real MeasureTheory Set

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- `pi/2 - arctan x` (equal to `arctan (1/x)` for `x > 0`, smooth across `0`). -/
noncomputable def acotS (x : ℝ) : ℝ := π / 2 - Real.arctan x

/-- `P(xi) = (2/pi)(d0 m + d2 (xi - xi^2 m))`, `m = pi/2 - arctan xi`: the closed form of `eq:K-aux2`. -/
noncomputable def auxPoissonG (d0 d2 ξ : ℝ) : ℝ :=
  2 / π * (d0 * acotS ξ + d2 * (ξ - ξ ^ 2 * acotS ξ))

lemma hasDerivAt_acotS (x : ℝ) : HasDerivAt acotS (-(1 / (1 + x ^ 2))) x := by
  have h := (hasDerivAt_const x (π / 2)).sub (Real.hasDerivAt_arctan x)
  have e : -(1 / (1 + x ^ 2)) = 0 - 1 / (1 + x ^ 2) := by ring
  rw [e]; exact h

lemma auxPoisson_eq_G (b ξ : ℝ) (hξ : 0 ≤ ξ) :
    auxPoisson b ξ = auxPoissonG (auxD0 b) (auxD2 b) ξ := by
  unfold auxPoisson auxPoissonG acotS
  split_ifs with h
  · subst h
    simp only [Real.arctan_zero, sub_zero]
    field_simp
    ring
  · have hpos : 0 < ξ := lt_of_le_of_ne hξ (Ne.symm h)
    rw [one_div, Real.arctan_inv_of_pos hpos]
    ring

/-- `eq:K-aux2`: the Poisson integral of `Q(v) = d0 + d2 v^2` on `(0, 1)`. -/
theorem auxPoissonG_eq_integral (d0 d2 : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    2 / π * ∫ v in (0 : ℝ)..1, ξ / (ξ ^ 2 + v ^ 2) * (d0 + d2 * v ^ 2) =
      auxPoissonG d0 d2 ξ := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun v : ℝ => d2 * ξ * v + (d0 - d2 * ξ ^ 2) * Real.arctan (v / ξ))
        (ξ / (ξ ^ 2 + x ^ 2) * (d0 + d2 * x ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun v : ℝ => v / ξ) (1 / ξ) x := (hasDerivAt_id x).div_const ξ
    have h2 := (h1.arctan).const_mul (d0 - d2 * ξ ^ 2)
    have h3 := ((hasDerivAt_id x).const_mul (d2 * ξ)).add h2
    refine h3.congr_deriv ?_
    have hx : ξ ^ 2 + x ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hint : IntervalIntegrable (fun x : ℝ => ξ / (ξ ^ 2 + x ^ 2) * (d0 + d2 * x ^ 2)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    have : ∀ x : ℝ, ξ ^ 2 + x ^ 2 ≠ 0 := fun x => by positivity
    fun_prop (disch := exact this _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [zero_div, Real.arctan_zero, one_div, Real.arctan_inv_of_pos hξ]
  unfold auxPoissonG acotS
  ring

/-- `arctan y >= 3y/(y^2 + 3)` for `y >= 0`. -/
lemma arctan_ge_pade {y : ℝ} (hy : 0 ≤ y) : 3 * y / (y ^ 2 + 3) ≤ Real.arctan y := by
  set f : ℝ → ℝ := fun y => Real.arctan y - 3 * y / (y ^ 2 + 3) with hf
  have hd : ∀ y : ℝ, HasDerivAt f (1 / (1 + y ^ 2) - 3 * (3 - y ^ 2) / (y ^ 2 + 3) ^ 2) y := by
    intro y
    have h1 := Real.hasDerivAt_arctan y
    have h2 : HasDerivAt (fun y : ℝ => 3 * y) 3 y := by simpa using (hasDerivAt_id y).const_mul 3
    have h3 : HasDerivAt (fun y : ℝ => y ^ 2 + 3) (2 * y) y := by
      simpa using ((hasDerivAt_id y).pow 2).add_const 3
    have h4 := h2.div h3 (by positivity)
    refine (h1.sub h4).congr_deriv ?_
    field_simp
    ring
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.2 fun y => (hd y).continuousAt).continuousOn
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y hy'
      rw [(hd y).deriv]
      have hy2 : 0 < y := by simpa using hy'
      have : 1 / (1 + y ^ 2) - 3 * (3 - y ^ 2) / (y ^ 2 + 3) ^ 2 =
          4 * y ^ 4 / ((1 + y ^ 2) * (y ^ 2 + 3) ^ 2) := by
        field_simp; ring
      rw [this]; positivity
  have := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show y ∈ Ici 0 from hy) hy
  simp only [hf, Real.arctan_zero, mul_zero, zero_div, sub_zero, zero_pow two_ne_zero, zero_add] at this
  linarith

/-- For `x >= 0`: `3x/(1 + 3x^2) <= pi/2 - arctan x`. -/
lemma acotS_ge {x : ℝ} (hx : 0 ≤ x) : 3 * x / (1 + 3 * x ^ 2) ≤ acotS x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp [acotS]; positivity
  · unfold acotS
    rw [← Real.arctan_inv_of_pos hpos]
    have := arctan_ge_pade (inv_nonneg.2 hx)
    have heq : 3 * x⁻¹ / (x⁻¹ ^ 2 + 3) = 3 * x / (1 + 3 * x ^ 2) := by
      field_simp
    linarith

/-- `S(xi) = d0 m + d2 (xi - xi^2 m)` and its derivative `S'(xi) = G(xi)/(1 + xi^2)`. -/
lemma hasDerivAt_auxS (d0 d2 x : ℝ) :
    HasDerivAt (fun ξ => d0 * acotS ξ + d2 * (ξ - ξ ^ 2 * acotS ξ))
      ((-d0 + d2 * (1 + 2 * x ^ 2 - 2 * x * (1 + x ^ 2) * acotS x)) / (1 + x ^ 2)) x := by
  have hm := hasDerivAt_acotS x
  have hid := hasDerivAt_id' x
  have h1 := (hm.const_mul d0).add
    ((hid.sub ((hasDerivAt_pow 2 x).mul hm)).const_mul d2)
  refine h1.congr_deriv ?_
  have : (1 + x ^ 2) ≠ 0 := by positivity
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp
  ring

/-- `G(xi) = -d0 + d2 (1 + 2 xi^2 - 2 xi (1 + xi^2) m)`, nonincreasing on `[0, infinity)` for `d2 >= 0`. -/
lemma auxG_antitone {d0 d2 : ℝ} (hd2 : 0 ≤ d2) :
    AntitoneOn (fun x : ℝ => -d0 + d2 * (1 + 2 * x ^ 2 - 2 * x * (1 + x ^ 2) * acotS x)) (Ici 0) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => -d0 + d2 * (1 + 2 * x ^ 2 - 2 * x * (1 + x ^ 2) * acotS x))
      (d2 * (6 * x - 2 * (1 + 3 * x ^ 2) * acotS x)) x := by
    intro x
    have hm := hasDerivAt_acotS x
    have hid := hasDerivAt_id' x
    have hp2 := hasDerivAt_pow 2 x
    have hA := (hp2.const_mul 2).const_add 1
    have hC := (hasDerivAt_pow 2 x).const_add 1
    have hB := (((hid.const_mul 2).mul hC).mul hm)
    have h5 := (hA.sub hB).const_mul d2 |>.const_add (-d0)
    refine h5.congr_deriv ?_
    have : (1 + x ^ 2) ≠ 0 := by positivity
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.mul_apply]
    field_simp
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · exact (continuous_iff_continuousAt.2 fun y => (hd y).continuousAt).continuousOn
  · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
  · intro y hy'
    rw [(hd y).deriv]
    have hy : 0 < y := by simpa using hy'
    have := acotS_ge hy.le
    have h1 : 0 < 1 + 3 * y ^ 2 := by positivity
    rw [div_le_iff₀ h1] at this
    apply mul_nonpos_of_nonneg_of_nonpos hd2
    nlinarith

/-- Endpoint-minimum principle (`d2 >= 0`, i.e. `Q = d0 + d2 v^2` nondecreasing on `[0, 1]`):
`min(P(0), P(X)) <= P(xi)` for `0 <= xi <= X`. -/
theorem auxPoissonG_endpoint_min {d0 d2 : ℝ} (hd2 : 0 ≤ d2) {ξ X : ℝ} (h0 : 0 ≤ ξ) (hX : ξ ≤ X) :
    min (auxPoissonG d0 d2 0) (auxPoissonG d0 d2 X) ≤ auxPoissonG d0 d2 ξ := by
  have hπ : 0 < 2 / π := by positivity
  set S : ℝ → ℝ := fun ξ => d0 * acotS ξ + d2 * (ξ - ξ ^ 2 * acotS ξ) with hS
  have hGS : ∀ t, auxPoissonG d0 d2 t = 2 / π * S t := fun t => rfl
  have hSd := hasDerivAt_auxS d0 d2
  have hSc : Continuous S := continuous_iff_continuousAt.2 fun y => (hSd y).continuousAt
  set Gd : ℝ → ℝ := fun x => -d0 + d2 * (1 + 2 * x ^ 2 - 2 * x * (1 + x ^ 2) * acotS x) with hGd
  have hanti := auxG_antitone (d0 := d0) hd2
  simp only [hGS]
  rw [← mul_min_of_nonneg _ _ hπ.le]
  apply mul_le_mul_of_nonneg_left _ hπ.le
  by_contra hlt
  push Not at hlt
  have hlt0 : S ξ < S 0 := lt_of_lt_of_le hlt (min_le_left _ _)
  have hltX : S ξ < S X := lt_of_lt_of_le hlt (min_le_right _ _)
  have hξ0 : 0 < ξ := by
    rcases h0.eq_or_lt with h | h
    · subst h; exact absurd hlt0 (lt_irrefl _)
    · exact h
  have hξX : ξ < X := by
    rcases hX.eq_or_lt with h | h
    · subst h; exact absurd hltX (lt_irrefl _)
    · exact h
  obtain ⟨c1, hc1, hc1e⟩ := exists_hasDerivAt_eq_slope S _ hξ0 hSc.continuousOn
    (fun x _ => hSd x)
  obtain ⟨c2, hc2, hc2e⟩ := exists_hasDerivAt_eq_slope S _ hξX hSc.continuousOn
    (fun x _ => hSd x)
  have hneg : Gd c1 / (1 + c1 ^ 2) < 0 := by
    rw [hc1e]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hpos : 0 < Gd c2 / (1 + c2 ^ 2) := by
    rw [hc2e]; exact div_pos (by linarith) (by linarith)
  have h1 : Gd c1 < 0 := by
    have := (div_neg_iff.1 hneg)
    rcases this with ⟨_, h⟩ | ⟨h, _⟩
    · nlinarith [sq_nonneg c1]
    · exact h
  have h2 : 0 < Gd c2 := by
    have := (div_pos_iff.1 hpos)
    rcases this with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · nlinarith [sq_nonneg c2]
  have hc1' : c1 ≤ c2 := by linarith [hc1.2, hc2.1]
  have := hanti (mem_Ici.2 hc1.1.le) (mem_Ici.2 (by linarith [hc2.1])) hc1'
  simp only [hGd] at h1 h2
  linarith

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.auxPoisson_eq_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms auxPoisson_eq_G

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.auxPoissonG_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms auxPoissonG_eq_integral

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.auxPoissonG_endpoint_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms auxPoissonG_endpoint_min

end FormalResearch.ModularBootstrap.Spin.SpinZ
