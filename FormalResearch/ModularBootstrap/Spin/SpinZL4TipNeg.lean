module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZTipCompact
public import FormalResearch.ModularBootstrap.Spin.SpinZTipSlit
public import FormalResearch.ModularBootstrap.Spin.SpinZF3Interior

/-!
# SPIN-Z Part L (L7): the shared deficit bound for Part I against `dν_V` (cases (a), (c))

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.4 (`spinnotes:L4`),
Part I against `dν_V`, case (c) ("the deficit quotient `12(U_orig + L_{Δ'})/ξ'` is continuous and
strictly negative on a compact set") and the second half of case (a) ("uniform negativity of
`12(U_orig + L_Δ)(b')` for `b'` uniformly separated from the plain tip").

**Route (deviation from the paper's continuity-plus-compactness argument).**  The compact set is
used only through `tip_uniform_compact` (the uniform `O(|ζ|⁵)` remainder of the tip expansion
`eq:L29a`/`eq:L29b` on a compact set of `A = sinh²(π b_t) ∈ [A₁, A₂]`, `Δ ∈ [0, Δ₂]`).  Joint
continuity of the quotient in `(b_t, Δ, ξ)` and a compactness argument on `0 ≤ ξ ≤ sinh(π b_t)`
are replaced by monotonicity of `b' ↦ U_orig(b') + L_Δ(b')` on `[0, b_t)` (the interior negativity
`isl:F3`(2), `uOrig_add_spinL_deriv_pos`):

* for `ξ = ζ_{b_t}(b') ≤ ξ₀` the expansion `12(U_orig + L_Δ)(b') = Re 𝒲(ξ)`,
  `𝒲(ξ) = c₁ ξ + c₃ ξ³ + O(ξ⁵)`, `c₁ = 12 C₁^orig(b_t, Δ) ≤ -γ`, gives `≤ -(γ/2) ξ`;
* for `ξ > ξ₀` the point `b''` with `ζ(b'') = ξ₀` satisfies `b'' > b'` (the chart is decreasing in
  `b'`), so `12(U_orig + L_Δ)(b') ≤ 12(U_orig + L_Δ)(b'') ≤ -(γ/2) ξ₀`.

Only `12 C₁^orig(b_t, Δ) ≤ -γ` is used at the tip (`K.4a` for case (c), `szF12_small_spin` for
case (a)); no continuity of `C₁` in `(b_t, Δ)` and no compactness in `ξ` are needed.

**Proved, unconditional** (guards `[propext, Classical.choice, Quot.sound]`):
* `uOrig_add_spinL_strictMonoOn`: `b' ↦ U_orig(b') + L_Δ(b')` is strictly increasing on `[0, b_t)`
  when `C₁(b_t, Δ) ≤ 0`.
* `tip_deficit_uniform`: the uniform bound `12(U_orig + L_Δ)(b') ≤ -c min(ξ, ξ₀)` for
  `A ∈ [A₁, A₂]`, `Δ ∈ [0, Δ₂]`, `12 C₁ ≤ -γ`, `0 ≤ b' < b_t`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Section 1: the real chart value and monotonicity of `U_orig + L_Δ` -/

/-- The real chart value `ξ = ζ_{b_t}(b') = √(sinh²(π b_t) - sinh²(π b'))/cosh(π b')`. -/
noncomputable def xiChart (bt b : ℝ) : ℝ :=
  √(Real.sinh (π * bt) ^ 2 - Real.sinh (π * b) ^ 2) / Real.cosh (π * b)

lemma continuous_xiChart (bt : ℝ) : Continuous (xiChart bt) := by
  unfold xiChart
  have hc : ∀ b : ℝ, Real.cosh (π * b) ≠ 0 := fun b => (Real.cosh_pos _).ne'
  fun_prop (disch := exact hc _)

lemma xiChart_self (bt : ℝ) : xiChart bt bt = 0 := by
  unfold xiChart; simp

lemma xiChart_pos {bt b : ℝ} (hb0 : 0 ≤ b) (hb : b < bt) : 0 < xiChart bt b := by
  unfold xiChart
  have h1 : Real.sinh (π * b) < Real.sinh (π * bt) :=
    Real.sinh_lt_sinh.mpr (mul_lt_mul_of_pos_left hb Real.pi_pos)
  have h0 : 0 ≤ Real.sinh (π * b) := Real.sinh_nonneg_iff.mpr (by positivity)
  refine div_pos (Real.sqrt_pos.mpr ?_) (Real.cosh_pos _)
  nlinarith

lemma sinh_sq_le_aOfBt {bt b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ bt) :
    Real.sinh (π * b) ^ 2 ≤ aOfBt bt := by
  have h1 : Real.sinh (π * b) ≤ Real.sinh (π * bt) :=
    Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hb Real.pi_pos.le)
  have h0 : 0 ≤ Real.sinh (π * b) := Real.sinh_nonneg_iff.mpr (by positivity)
  unfold aOfBt
  exact pow_le_pow_left₀ h0 h1 2

lemma zetaB_ofReal_eq_xiChart {bt b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ bt) :
    zetaB (aOfBt bt) (b : ℂ) = ((xiChart bt b : ℝ) : ℂ) := by
  rw [zetaB_real (sinh_sq_le_aOfBt hb0 hb)]
  rfl

lemma continuousOn_uOrig_add_spinL {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) :
    ContinuousOn (fun t : ℝ => uOrig bt Δ (t : ℂ) + spinL Δ t) (Ico 0 bt) := by
  have h1 : ContinuousOn (fun t : ℝ => uOrig bt Δ (t : ℂ)) (Ico 0 bt) :=
    (continuousOn_uOrig_real hbt hΔ).mono fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have h2 : ContinuousOn (spinL Δ) (Ico 0 bt) := by
    have : Continuous (spinL Δ) := by unfold spinL; fun_prop
    exact this.continuousOn
  exact h1.add h2

/-- `b' ↦ U_orig^{(b_t)}(b') + L_Δ(b')` is strictly increasing on `[0, b_t)` when
`C₁(b_t, Δ) ≤ 0` (the derivative is positive by `isl:F3`(2), `uOrig_add_spinL_deriv_pos`). -/
theorem uOrig_add_spinL_strictMonoOn {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ)
    (hC1 : szC1 bt Δ ≤ 0) :
    StrictMonoOn (fun t : ℝ => uOrig bt Δ (t : ℂ) + spinL Δ t) (Ico 0 bt) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 bt) (continuousOn_uOrig_add_spinL hbt hΔ) ?_
  intro t ht
  rw [interior_Ico] at ht
  exact uOrig_add_spinL_deriv_pos hbt hΔ hC1 ht.1 ht.2

/-- For real `x ≥ 0` and `Δ ≥ 0`, `L_Δ(x)` is the real part of the holomorphic exponent
`spinLC Δ x`. -/
lemma spinLC_ofReal {Δ x : ℝ} (hΔ : 0 ≤ Δ) (hx : 0 ≤ x) :
    (spinLC Δ (x : ℂ)).re = spinL Δ x := by
  unfold spinLC spinL
  have e : (x : ℂ) ^ 2 + (Δ : ℂ) = ((x ^ 2 + Δ : ℝ) : ℂ) := by push_cast; ring
  rw [e, csqrt_ofReal (by positivity), abs_of_nonneg hx]
  have : (π / 3 : ℂ) * (((√(x ^ 2 + Δ) : ℝ) : ℂ) + (x : ℂ)) =
      (((π / 3 * (√(x ^ 2 + Δ) + x) : ℝ)) : ℂ) := by push_cast; ring
  rw [this, Complex.ofReal_re]

/-- The tip expansion on the real chart: for `0 < b' < b_t` with `ξ = ζ_{b_t}(b') < 1`,
`12 (U_orig(b') + L_Δ(b')) = Re 𝒲(ξ)`. -/
lemma twelve_uOrig_add_spinL_eq_re_tipW {bt Δ b : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) (hb0 : 0 < b)
    (hb : b < bt) (hξ : xiChart bt b < 1) :
    12 * (uOrig bt Δ (b : ℂ) + spinL Δ b) =
      (tipW (tipG (aOfBt bt) Δ) (tipF (aOfBt bt) Δ) ((xiChart bt b : ℝ) : ℂ)).re := by
  have hmem : (b : ℂ) ∈ slitStrip bt := by
    refine ⟨by simp, ?_⟩
    rintro ⟨-, h⟩
    simp only [Complex.ofReal_re] at h
    rw [abs_of_pos hb0] at h
    linarith
  have hz := zetaB_ofReal_eq_xiChart hb0.le hb.le
  have hn : ‖zetaB (aOfBt bt) (b : ℂ)‖ < 1 := by
    rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (xiChart_pos hb0.le hb)]
    exact hξ
  have h := twelve_uOrig_add_re_spinLC hbt hΔ hmem (by simpa using hb0) hn
  rw [hz, spinLC_ofReal hΔ hb0.le] at h
  exact h

/-! ### Section 2: the uniform deficit bound -/

/-- **Uniform deficit bound** (shared core of `spinnotes:L4`, Part I against `dν_V`, cases (a)
and (c)).  For `0 < A₁ ≤ A₂`, `0 ≤ Δ₂`, `γ > 0` there are `ξ₀ ∈ (0, 1)` and `c > 0` such that for
all `b_t > 0`, `Δ ∈ [0, Δ₂]` with `A = sinh²(π b_t) ∈ [A₁, A₂]` and `12 C₁^orig(b_t, Δ) ≤ -γ`, and
every `0 ≤ b' < b_t`,
`12 (U_orig^{(b_t)}(b') + L_Δ(b')) ≤ -c min(ξ, ξ₀)`, `ξ = ζ_{b_t}(b')`. -/
theorem tip_deficit_uniform {A₁ A₂ Δ₂ γ : ℝ} (hA₁ : 0 < A₁) (hA₂ : A₁ ≤ A₂) (hΔ₂ : 0 ≤ Δ₂)
    (hγ : 0 < γ) :
    ∃ ξ₀ c : ℝ, 0 < ξ₀ ∧ ξ₀ < 1 ∧ 0 < c ∧
      ∀ {bt Δ : ℝ}, 0 < bt → A₁ ≤ aOfBt bt → aOfBt bt ≤ A₂ → 0 ≤ Δ → Δ ≤ Δ₂ →
        12 * szC1 bt Δ ≤ -γ →
        ∀ {b : ℝ}, 0 ≤ b → b < bt →
          12 * (uOrig bt Δ (b : ℂ) + spinL Δ b) ≤ -c * min (xiChart bt b) ξ₀ := by
  obtain ⟨r, M, N, C, hr, hr1, hC, hTU⟩ := tip_uniform_compact hA₁ hA₂ hΔ₂
  set Cb : ℝ := tipCbound r M N with hCb
  have hCb0 : 0 ≤ Cb := by
    have h1 := (hTU A₁ 0 le_rfl hA₂ le_rfl hΔ₂).1
    have hζ : ‖((r / 2 : ℝ) : ℂ)‖ = r / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h3 := h1.tipW_taylor (ζ := ((r / 2 : ℝ) : ℂ)) hζ.le
    have h5 : 0 < ‖((r / 2 : ℝ) : ℂ)‖ ^ 5 := by rw [hζ]; positivity
    exact (mul_nonneg_iff_of_pos_right h5).1 ((norm_nonneg _).trans h3)
  set Q : ℝ := C + Cb + 1 with hQ
  have hQ0 : 0 < Q := by positivity
  set ξ₀ : ℝ := min (r / 2) (γ / (2 * Q)) with hξ₀
  have hξ₀0 : 0 < ξ₀ := lt_min (by positivity) (by positivity)
  have hξ₀r : ξ₀ ≤ r / 2 := min_le_left _ _
  have hξ₀γ : ξ₀ ≤ γ / (2 * Q) := min_le_right _ _
  have hξ₀1 : ξ₀ < 1 := by linarith
  refine ⟨ξ₀, γ / 2, hξ₀0, hξ₀1, by positivity, ?_⟩
  intro bt Δ hbt hAlo hAhi hΔ0 hΔhi hc1
  obtain ⟨hH, hc3⟩ := hTU (aOfBt bt) Δ hAlo hAhi hΔ0 hΔhi
  have hC1 : szC1 bt Δ ≤ 0 := by linarith
  have hmono := uOrig_add_spinL_strictMonoOn hbt hΔ0 hC1
  set f : ℝ → ℝ := fun t => uOrig bt Δ (t : ℂ) + spinL Δ t with hf
  -- Step 1: the bound for `0 < b < bt` with `ξ(b) ≤ ξ₀`
  have step1 : ∀ {b : ℝ}, 0 < b → b < bt → xiChart bt b ≤ ξ₀ →
      12 * f b ≤ -(γ / 2) * xiChart bt b := by
    intro b hb0 hb hξb
    set ξ : ℝ := xiChart bt b with hξdef
    have hξpos : 0 < ξ := xiChart_pos hb0.le hb
    have hξ1 : ξ < 1 := lt_of_le_of_lt hξb hξ₀1
    have heq := twelve_uOrig_add_spinL_eq_re_tipW hbt hΔ0 hb0 hb hξ1
    have htay := hH.tipW_taylor (ζ := (ξ : ℂ)) (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hξpos]; linarith)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hξpos] at htay
    rw [tipC1_eq hbt hΔ0] at htay
    set W : ℂ := tipW (tipG (aOfBt bt) Δ) (tipF (aOfBt bt) Δ) (ξ : ℂ) with hW
    have hre : W.re ≤ 12 * szC1 bt Δ * ξ + C * ξ ^ 3 + Cb * ξ ^ 5 := by
      have h1 : |(W - ((12 * szC1 bt Δ : ℝ) : ℂ) * (ξ : ℂ) -
          tipC3 (tipG (aOfBt bt) Δ) (tipF (aOfBt bt) Δ) * (ξ : ℂ) ^ 3).re| ≤ Cb * ξ ^ 5 :=
        (Complex.abs_re_le_norm _).trans htay
      have h2 : |(tipC3 (tipG (aOfBt bt) Δ) (tipF (aOfBt bt) Δ) * (ξ : ℂ) ^ 3).re| ≤ C * ξ ^ 3 := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hξpos]
        exact mul_le_mul_of_nonneg_right hc3 (by positivity)
      have h3 := (abs_le.mp h1).2
      have h4 := (abs_le.mp h2).2
      have e : (((12 * szC1 bt Δ : ℝ) : ℂ) * (ξ : ℂ)).re = 12 * szC1 bt Δ * ξ := by
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
      rw [Complex.sub_re, Complex.sub_re, e] at h3
      linarith only [h3, h4]
    have hpoly : C * ξ ^ 3 + Cb * ξ ^ 5 ≤ (γ / 2) * ξ := by
      have hξ2 : ξ ^ 2 ≤ ξ₀ := by nlinarith [hξpos, hξb, hξ₀1]
      have hξ2' : ξ ^ 2 ≤ γ / (2 * Q) := hξ2.trans hξ₀γ
      have hQξ : Q * ξ ^ 2 ≤ γ / 2 := by
        calc Q * ξ ^ 2 ≤ Q * (γ / (2 * Q)) := mul_le_mul_of_nonneg_left hξ2' hQ0.le
          _ = γ / 2 := by field_simp
      have hξ4 : ξ ^ 4 ≤ ξ ^ 2 := by nlinarith [sq_nonneg ξ, hξ1, hξpos]
      have : C * ξ ^ 3 + Cb * ξ ^ 5 ≤ (C + Cb) * ξ ^ 2 * ξ := by
        have : Cb * ξ ^ 5 ≤ Cb * ξ ^ 2 * ξ := by
          have : ξ ^ 5 ≤ ξ ^ 2 * ξ := by
            have : ξ ^ 5 = ξ ^ 4 * ξ := by ring
            rw [this]; exact mul_le_mul_of_nonneg_right hξ4 hξpos.le
          nlinarith
        nlinarith
      have h2 : (C + Cb) * ξ ^ 2 ≤ γ / 2 := by nlinarith
      nlinarith
    have hc1ξ : 12 * szC1 bt Δ * ξ ≤ -γ * ξ := mul_le_mul_of_nonneg_right hc1 hξpos.le
    show 12 * (uOrig bt Δ (b : ℂ) + spinL Δ b) ≤ _
    rw [heq]
    linarith only [hre, hpoly, hc1ξ]
  -- Step 2: the bound for `0 < b < bt` in general
  have step2 : ∀ {b : ℝ}, 0 < b → b < bt → 12 * f b ≤ -(γ / 2) * min (xiChart bt b) ξ₀ := by
    intro b hb0 hb
    by_cases hξb : xiChart bt b ≤ ξ₀
    · rw [min_eq_left hξb]; exact step1 hb0 hb hξb
    · rw [not_le] at hξb
      rw [min_eq_right hξb.le]
      -- intermediate value: `b'' ∈ [b, bt]` with `ξ(b'') = ξ₀`
      have hcont : ContinuousOn (xiChart bt) (Icc b bt) := (continuous_xiChart bt).continuousOn
      have hivt := intermediate_value_Icc' hb.le hcont
      have hmem : ξ₀ ∈ Icc (xiChart bt bt) (xiChart bt b) := by
        rw [xiChart_self]; exact ⟨hξ₀0.le, hξb.le⟩
      obtain ⟨b2, hb2, hb2ξ⟩ := hivt hmem
      have hb2lt : b2 < bt := by
        refine lt_of_le_of_ne hb2.2 ?_
        rintro rfl
        rw [xiChart_self] at hb2ξ
        exact hξ₀0.ne' hb2ξ.symm
      have hb2pos : 0 < b2 := lt_of_lt_of_le hb0 hb2.1
      have h1 := step1 hb2pos hb2lt (by rw [hb2ξ])
      rw [hb2ξ] at h1
      have h2 : f b ≤ f b2 := hmono.monotoneOn ⟨hb0.le, hb⟩ ⟨hb2pos.le, hb2lt⟩ hb2.1
      linarith
  -- Step 3: `b = 0` by continuity
  intro b hb0 hb
  rcases hb0.eq_or_lt with rfl | hbpos
  · have hgc : ContinuousOn (fun t : ℝ => 12 * f t + (γ / 2) * min (xiChart bt t) ξ₀) (Ico 0 bt) :=
      (continuousOn_uOrig_add_spinL hbt hΔ0).const_smul (12 : ℝ) |>.add
        ((continuous_const.mul ((continuous_xiChart bt).min continuous_const)).continuousOn)
    have hcl : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) bt) := by
      rw [closure_Ioo hbt.ne]; exact ⟨le_rfl, hbt.le⟩
    have hz := ContinuousWithinAt.closure_le (f := fun t : ℝ => 12 * f t + (γ / 2) * min (xiChart bt t) ξ₀)
      (g := fun _ => (0 : ℝ)) (s := Ioo (0 : ℝ) bt) hcl
      ((hgc 0 ⟨le_rfl, hbt⟩).mono Ioo_subset_Ico_self) continuousWithinAt_const
      (fun y hy => by
        have := step2 hy.1 hy.2
        linarith)
    linarith
  · exact step2 hbpos hb

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.uOrig_add_spinL_strictMonoOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.uOrig_add_spinL_strictMonoOn

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tip_deficit_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.tip_deficit_uniform

end FormalResearch.ModularBootstrap.Spin.SpinZ
