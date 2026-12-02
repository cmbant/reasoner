module

public import FormalResearch.ModularBootstrap.Spin.SpinZSzC1Mono

/-!
# SPIN-Z: the small-`b_t` bound `isl:eq-F23` for the tip coefficient

Paper II `spinning_integer_poincare.tex`, `isl:F3`(1), `eq:F23`: for `0 < b_t` with `sinh(pi b_t) <= 1` and `Delta >= 0`,
`C_1(b_t, Delta) <= (2/(3 pi)) log sinh(pi b_t) + (2/3) sqrt(Delta)`.
With `s_0 = -log sinh(pi b_t) >= 0` the integrand `1 - x/sqrt(x^2 + Delta)` is `<= 1` on `[0, s_0]`, and for
`s = s_0 + r` one has `x(s; b_t) >= r/pi`, so the tail is at most
`int_0^infty (1 - y/sqrt(y^2 + Delta)) ds = pi sqrt(Delta)` (`y = (s - s_0)/pi`; antiderivative `pi (y - sqrt(y^2 + Delta))`).
-/

@[expose] public section

open Real MeasureTheory Set Filter Topology

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- `int_{s_0}^infty (1 - y/sqrt(y^2 + Delta)) ds = pi sqrt(Delta)`, `y = (s - s_0)/pi`, with integrability. -/
lemma tail_integral {s0 Δ : ℝ} (hΔ : 0 ≤ Δ) :
    IntegrableOn (fun s : ℝ => 1 - ((s - s0) / π) / √(((s - s0) / π) ^ 2 + Δ)) (Ioi s0) ∧
    ∫ s in Ioi s0, (1 - ((s - s0) / π) / √(((s - s0) / π) ^ 2 + Δ)) = π * √Δ := by
  have hπ := Real.pi_pos
  set G : ℝ → ℝ := fun s => π * (((s - s0) / π) - √(((s - s0) / π) ^ 2 + Δ)) with hG
  have hderiv : ∀ s ∈ Ioi s0, HasDerivAt G (1 - ((s - s0) / π) / √(((s - s0) / π) ^ 2 + Δ)) s := by
    intro s hs
    have hs' : 0 < s - s0 := sub_pos.2 hs
    have hy : 0 < (s - s0) / π := by positivity
    have hpos : 0 < ((s - s0) / π) ^ 2 + Δ := by positivity
    have h1 : HasDerivAt (fun s : ℝ => (s - s0) / π) (1 / π) s :=
      ((hasDerivAt_id s).sub_const s0).div_const π
    have h2 := (h1.pow 2).add_const Δ
    have h3 := h2.sqrt hpos.ne'
    have h4 := (h1.sub h3).const_mul π
    refine h4.congr_deriv ?_
    have hsq : √(((s - s0) / π) ^ 2 + Δ) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
    generalize √(((s - s0) / π) ^ 2 + Δ) = t at hsq ⊢
    field_simp
  have hlim : Tendsto G atTop (𝓝 0) := by
    have hy : Tendsto (fun s : ℝ => (s - s0) / π) atTop atTop :=
      (tendsto_atTop_add_const_right _ (-s0) tendsto_id).atTop_div_const hπ |>.congr
        fun s => by simp [sub_eq_add_neg]
    have hz : Tendsto (fun y : ℝ => y - √(y ^ 2 + Δ)) atTop (𝓝 0) := by
      have hup : ∀ y : ℝ, 0 < y → y - √(y ^ 2 + Δ) ≤ 0 := fun y hy => by
        have : y ≤ √(y ^ 2 + Δ) := Real.le_sqrt_of_sq_le (by linarith)
        linarith
      have hlo : ∀ y : ℝ, 0 < y → -(Δ / y) ≤ y - √(y ^ 2 + Δ) := fun y hy => by
        have h1 : √(y ^ 2 + Δ) ≤ y + Δ / y := by
          rw [Real.sqrt_le_left (by positivity)]
          have : (y + Δ / y) ^ 2 = y ^ 2 + 2 * Δ + (Δ / y) ^ 2 := by field_simp; ring
          rw [this]; nlinarith [sq_nonneg (Δ / y)]
        linarith
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun y => -(Δ / y)) (h := fun _ => 0) ?_
        tendsto_const_nhds ?_ ?_
      · simpa using (tendsto_const_nhds (x := Δ)).div_atTop tendsto_id |>.neg
      · filter_upwards [eventually_gt_atTop 0] with y hy using hlo y hy
      · filter_upwards [eventually_gt_atTop 0] with y hy using hup y hy
    simpa [hG] using (hz.comp hy).const_mul π
  have hg0 : G s0 = -(π * √Δ) := by
    simp only [hG, sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add]
    ring
  have hcont : ContinuousWithinAt G (Ici s0) s0 := by
    have : Continuous G := by
      simp only [hG]
      fun_prop
    exact this.continuousWithinAt
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun s hs => by
    have hy : 0 < (s - s0) / π := by have := sub_pos.2 hs; positivity
    have : (s - s0) / π ≤ √(((s - s0) / π) ^ 2 + Δ) := Real.le_sqrt_of_sq_le (by linarith)
    have hpos : 0 < √(((s - s0) / π) ^ 2 + Δ) := lt_of_lt_of_le hy this
    have : ((s - s0) / π) / √(((s - s0) / π) ^ 2 + Δ) ≤ 1 := by
      rw [div_le_one hpos]; exact Real.le_sqrt_of_sq_le (by linarith)
    linarith) hlim
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv (fun s hs => by
    have hy : 0 < (s - s0) / π := by have := sub_pos.2 hs; positivity
    have : (s - s0) / π ≤ √(((s - s0) / π) ^ 2 + Δ) := Real.le_sqrt_of_sq_le (by linarith)
    have hpos : 0 < √(((s - s0) / π) ^ 2 + Δ) := lt_of_lt_of_le hy this
    have : ((s - s0) / π) / √(((s - s0) / π) ^ 2 + Δ) ≤ 1 := by
      rw [div_le_one hpos]; exact Real.le_sqrt_of_sq_le (by linarith)
    linarith) hlim, hg0]
  ring

/-- `isl:eq-F23`. -/
theorem szC1_le_tip {bt Δ : ℝ} (hbt : 0 < bt) (hσ : Real.sinh (π * bt) ≤ 1) (hΔ : 0 ≤ Δ) :
    szC1 bt Δ ≤ 2 / (3 * π) * Real.log (Real.sinh (π * bt)) + 2 / 3 * √Δ := by
  have hπ := Real.pi_pos
  have hσpos : 0 < Real.sinh (π * bt) := Real.sinh_pos_iff.2 (by positivity)
  set ℓ := Real.log (Real.sinh (π * bt)) with hℓdef
  have hℓ : ℓ ≤ 0 := Real.log_nonpos hσpos.le hσ
  set s0 := -ℓ with hs0def
  have hs0 : 0 ≤ s0 := by linarith
  have hint := szPhi_integrableOn hbt hΔ
  have hsplit : Ioi (0 : ℝ) = Ioc 0 s0 ∪ Ioi s0 := (Ioc_union_Ioi_eq_Ioi hs0).symm
  have hI : ∫ s in Ioi (0 : ℝ), szPhi bt Δ s ≤ s0 + π * √Δ := by
    rw [hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set (by rw [hsplit]; exact subset_union_left))
      (hint.mono_set (by rw [hsplit]; exact subset_union_right))]
    have h1 : ∫ s in Ioc (0 : ℝ) s0, szPhi bt Δ s ≤ s0 := by
      have hc : ∫ _ in Ioc (0 : ℝ) s0, (1 : ℝ) = s0 := by
        simp [Measure.real, Real.volume_Ioc, hs0]
      calc ∫ s in Ioc (0 : ℝ) s0, szPhi bt Δ s ≤ ∫ _ in Ioc (0 : ℝ) s0, (1 : ℝ) :=
            setIntegral_mono_on (hint.mono_set (by rw [hsplit]; exact subset_union_left))
              (by simp) measurableSet_Ioc fun s _ => szPhi_le_one hbt hΔ s
        _ = s0 := hc
    have h2 : ∫ s in Ioi s0, szPhi bt Δ s ≤ π * √Δ := by
      obtain ⟨hti, htv⟩ := tail_integral (s0 := s0) hΔ
      rw [← htv]
      refine setIntegral_mono_on (hint.mono_set (by rw [hsplit]; exact subset_union_right)) hti
        measurableSet_Ioi fun s hs => ?_
      have hs' : 0 < s - s0 := sub_pos.2 hs
      have hy : 0 < (s - s0) / π := by positivity
      have hyx : (s - s0) / π ≤ szX bt s := by
        have := szX_ge hbt s
        rwa [show s - s0 = s + ℓ by rw [hs0def]; ring]
      have := div_sqrt_mono hy hyx hΔ le_rfl
      unfold szPhi
      linarith
    linarith
  rw [szC1_eq]
  have h3 := mul_le_mul_of_nonneg_left hI (by positivity : (0 : ℝ) ≤ 2 / (3 * π))
  have h4 : 2 / (3 * π) * (π * √Δ) = 2 / 3 * √Δ := by field_simp
  have h5 : 2 / (3 * π) * s0 = -(2 / (3 * π) * ℓ) := by rw [hs0def]; ring
  have h6 : 4 / (3 * π) * ℓ = 2 / (3 * π) * ℓ * 2 := by ring
  rw [mul_add] at h3
  linarith

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.szC1_le_tip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms szC1_le_tip

end FormalResearch.ModularBootstrap.Spin.SpinZ
