module

public import FormalResearch.ModularBootstrap.Spin.SpinZTipJet
public import FormalResearch.ModularBootstrap.Spin.SpinZEnclosures

/-!
# SPIN-Z: the near-tip slit cap `T_{A,Δ}(v) ≤ C Δ² v²` (`eq:L-local-slit` for `v ≤ v₁`)

Paper `CFT/modular_bootstrap/paper/spinning_integer_exact_slope.tex` (`spinnotes:K4`(1), the trial-radius
envelope `T_{A,Δ}`, `IsSlitMajTrial`) and `spinning_integer_liouville.tex` (`eq:L-local-slit`, used for
`B_S = O(Δ²)` in `spinnotes:L3a`).  The certificate bins give the bound on `0 < v ≤ 0.86`; here it is proved
analytically for `0 < v ≤ v₁` from the `eq:K16` structure, with no new enclosure field.

Route.  At `ζ = -i v` (`p4DataHat_slit`) write `q_* = q_*(-iv)`, `z = q/q_*`.  `eq:K16` gives
`P_4(q) - h_4 = g_1 (q - q_*) + R`, `g_1 q_* = u` with `u = G₁ x coth(π x) - 2` **real** and
`c_g v²/2 ≤ u ≤ 2 c_g v²` (from `g1_bCothHat_jet`), and `R = O(v³)|q - q_*|²` (from
`p4DataHat_small_coeffs`, `|w| ≤ 1/2`).  Since `Re(z - 1) = s + s²/2 - |z-1|²/2` exactly with
`s = |z| - 1`, the `-(u/2)|z-1|²` term absorbs `R` for `v ≤ v₁` (`slit_point_bound`):
`Re(P_4(q) - h_4) ≤ u (s + s²/2)`.  With `q = e^{-π/(y+t)} e^{iθ}`, `|q_*| = e^{-π/x(v;1)}`,
`s = e^{a} - 1`, `a = π/x(v;1) - π/(y+t)` and `y² ≤ x(v;1)² + Δ` (`x(v;A) ≤ x(v;1)` for `A ≤ 1`),
`a ≤ (π/ξ_*²)(Δ/ξ_* + t)` when `a > 0`, so the exponent is `≤ K Δ v² (Δ + t) - 2π t²/(y+t)`, and the
trial optimisation `trial_opt` gives `≤ C Δ² v²` (`slit_trial_cap`).  Only `κ ≤ κ_*` and `0 < Δ ≤ 1`
are used (not `κ_* - κ ≤ Δ`).  `slit_clamp` / `slit_clamp_k1` clamp a witness `Tm` (e.g. from
`k1_slit`) by this cap on `v ≤ v₁`; budgets only improve.  Everything is proved.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Real-variable lemmas -/

/-- The trial-radius optimisation: `b t - 2π t²/(y+t) ≤ b² Y₀/(4π)` for `0 < y ≤ Y₀`, `0 ≤ b ≤ π`. -/
lemma trial_opt {y Y0 b t : ℝ} (hy : 0 < y) (hyY : y ≤ Y0) (hb : b ≤ π)
    (ht : 0 ≤ t) : b * t - 2 * π * t ^ 2 / (y + t) ≤ b ^ 2 * Y0 / (4 * π) := by
  have hπ := Real.pi_pos
  have hY : 0 < Y0 := lt_of_lt_of_le hy hyY
  by_cases h : t ≤ Y0
  · have h1 : π * t ^ 2 / Y0 ≤ 2 * π * t ^ 2 / (y + t) := by
      rw [div_le_div_iff₀ hY (by positivity)]
      nlinarith [mul_nonneg hπ.le (sq_nonneg t), mul_nonneg (mul_nonneg hπ.le (sq_nonneg t)) (sub_nonneg.2 h),
        mul_nonneg (mul_nonneg hπ.le (sq_nonneg t)) (sub_nonneg.2 hyY)]
    have h2 : b * t - π * t ^ 2 / Y0 ≤ b ^ 2 * Y0 / (4 * π) := by
      have e : b ^ 2 * Y0 / (4 * π) + π * t ^ 2 / Y0 - b * t =
          (2 * π * t - b * Y0) ^ 2 / (4 * π * Y0) := by
        field_simp; ring
      have : 0 ≤ (2 * π * t - b * Y0) ^ 2 / (4 * π * Y0) := by positivity
      linarith
    linarith
  · push Not at h
    have h1 : π * t ≤ 2 * π * t ^ 2 / (y + t) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg hπ.le ht, mul_nonneg (mul_nonneg hπ.le ht) (sub_nonneg.2 (show y ≤ t by linarith))]
    have h3 : 0 ≤ b ^ 2 * Y0 / (4 * π) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.2 hb) ht]


/-! ### The slit coordinate `x(v; A)` -/

lemma slitX_mono_A {A B v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) (hAB : A ≤ B) :
    slitX A v ≤ slitX B v := by
  unfold slitX
  have h1 : 0 < 1 - v ^ 2 := by nlinarith
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  apply Real.arsinh_le_arsinh.2
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_right (by linarith) h1.le

lemma xiStar_le_slitX_one {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) : xiStar ≤ slitX 1 v := by
  unfold slitX xiStar
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  apply Real.arsinh_le_arsinh.2
  have h1 : 0 < 1 - v ^ 2 := by nlinarith
  calc (1 : ℝ) = √1 := by simp
    _ ≤ _ := by
      apply Real.sqrt_le_sqrt
      rw [le_div_iff₀ h1]; nlinarith [sq_nonneg v]

lemma slitX_one_le {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2) :
    slitX 1 v ≤ Real.arsinh 2 / π := by
  unfold slitX
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  apply Real.arsinh_le_arsinh.2
  have h1 : 0 < 1 - v ^ 2 := by nlinarith
  rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  apply Real.sqrt_le_sqrt
  rw [div_le_iff₀ h1]; nlinarith [sq_nonneg v]

lemma btOf_le_xiStar {κ Δ : ℝ} (hκ : κ ≤ kappaStar) (hΔ : 0 ≤ Δ) : btOf κ Δ ≤ xiStar := by
  unfold btOf
  rw [show xiStar = √(xiStar ^ 2) from (Real.sqrt_sq xiStar_pos.le).symm]
  apply Real.sqrt_le_sqrt
  unfold kappaStar at hκ
  rw [div_le_iff₀ (by norm_num)]
  apply max_le (by nlinarith [sq_nonneg xiStar])
  linarith

lemma AOf_nonneg (κ Δ : ℝ) : 0 ≤ AOf κ Δ := by unfold AOf; positivity

lemma AOf_le_one {κ Δ : ℝ} (hκ : κ ≤ kappaStar) (hΔ : 0 ≤ Δ) : AOf κ Δ ≤ 1 := by
  unfold AOf
  have hb := btOf_le_xiStar hκ hΔ
  have h0 : 0 ≤ btOf κ Δ := Real.sqrt_nonneg _
  have h1 : Real.sinh (π * btOf κ Δ) ≤ 1 := by
    rw [← sinh_pi_mul_xiStar]
    exact Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left hb Real.pi_pos.le)
  have h2 : 0 ≤ Real.sinh (π * btOf κ Δ) := Real.sinh_nonneg_iff.2 (by positivity)
  nlinarith


/-! ### The `P_4` increment on the reference slit, from `eq:K16` -/

/-- **Slit increment bound** (the `eq:K16` structure at `ζ = -i v`, `v ≤ v₁`): with `q_* = q_*(-iv)`,
`z = q/q_*` and `u = g_1 q_*` real with `c_g v²/2 ≤ u ≤ 2 c_g v²`,
`Re (P_4(q) - h_4) ≤ u (|z| - 1 + (|z| - 1)²/2)` for `|q| ≤ 1`, and `|q_*| = exp(-π/x(v;1))`. -/
theorem slit_point_bound : ∃ v₁ : ℝ, 0 < v₁ ∧ v₁ ≤ 1 / 2 ∧ ∀ v : ℝ, 0 < v → v ≤ v₁ →
    ∃ ur : ℝ, cg * v ^ 2 / 2 ≤ ur ∧ ur ≤ 2 * cg * v ^ 2 ∧
      ‖(p4Slit v).qs‖ = Real.exp (-(π / slitX 1 v)) ∧
      ∀ q : ℂ, ‖q‖ ≤ 1 →
        ((p4Slit v).P q - (p4Slit v).h).re ≤
          ur * (‖q / (p4Slit v).qs‖ - 1 + (‖q / (p4Slit v).qs‖ - 1) ^ 2 / 2) := by
  obtain ⟨r1, hr1, hr11, C1, h1⟩ := g1_bCothHat_jet
  obtain ⟨δ, Cj, hδ, hCj, hjet⟩ := p4_tip_jet
  obtain ⟨Cc, hCc, hc⟩ := p4DataHat_small_coeffs
  have hcg : 0 < cg := cg_pos
  refine ⟨min (min r1 δ) (min (1 / 2) (min (cg / (2 * (|C1| + 1))) (cg / (192 * Cc + 1)))),
    lt_min (lt_min hr1 hδ) (lt_min (by norm_num) (lt_min (by positivity) (by positivity))),
    (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  intro v hv0 hvle
  have hv1' : v ≤ r1 := hvle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hv2' : v ≤ δ := hvle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hvhalf : v ≤ 1 / 2 := hvle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hvC1 : v ≤ cg / (2 * (|C1| + 1)) :=
    hvle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hvCc : v ≤ cg / (192 * Cc + 1) :=
    hvle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hv1 : v < 1 := by linarith
  set ζ : ℂ := -Complex.I * (v : ℂ) with hζ
  have hre : 0 ≤ ζ.re := by simp [hζ]
  have hnζ : ‖ζ‖ = v := by simp [hζ, abs_of_pos hv0]
  have hS : p4DataHat ζ = p4Slit v := p4DataHat_slit hv0.le hv1
  rw [← hS]
  set x0 := slitX 1 v with hx0
  have hx0pos : 0 < x0 := lt_of_lt_of_le xiStar_pos (xiStar_le_slitX_one hv0.le hv1)
  -- the real number `u`
  set ur : ℝ := G1 * (x0 * (Real.cosh (π * x0) / Real.sinh (π * x0))) - 2 with hur
  have hu : (G1 : ℂ) * bCothHat ζ - 2 = (ur : ℂ) := by
    rw [hζ, bCothHat_slit hv0.le hv1, hur]
    unfold cothC
    push_cast
    rfl
  have hjetu : |ur - cg * v ^ 2| ≤ |C1| * v ^ 3 := by
    have hj := h1 ζ hre (hnζ.symm ▸ hv1')
    rw [hu, hnζ] at hj
    have e : (ur : ℂ) + (cg : ℂ) * ζ ^ 2 = ((ur - cg * v ^ 2 : ℝ) : ℂ) := by
      rw [hζ]; push_cast
      have : (-Complex.I * (v : ℂ)) ^ 2 = -(v : ℂ) ^ 2 := by
        rw [mul_pow, neg_sq, Complex.I_sq]; ring
      rw [this]; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs] at hj
    exact hj.trans (mul_le_mul_of_nonneg_right (le_abs_self C1) (by positivity))
  have hC1v : |C1| * v ^ 3 ≤ cg * v ^ 2 / 2 := by
    have : |C1| * v ≤ cg / 2 := by
      have h2 : v * (2 * (|C1| + 1)) ≤ cg := by
        rwa [le_div_iff₀ (by positivity)] at hvC1
      nlinarith [abs_nonneg C1]
    nlinarith [sq_nonneg v, mul_nonneg (sq_nonneg v) (abs_nonneg C1)]
  have hur_lo : cg * v ^ 2 / 2 ≤ ur := by
    have := (abs_le.mp (hjetu.trans hC1v)).1; linarith
  have hur_hi : ur ≤ 2 * cg * v ^ 2 := by
    have := (abs_le.mp (hjetu.trans hC1v)).2; nlinarith [sq_nonneg v]
  refine ⟨ur, hur_lo, hur_hi, ?_, ?_⟩
  · show ‖Complex.exp (-FStarHat ζ)‖ = _
    rw [Complex.norm_exp, Complex.neg_re, hζ, FStarHat_slit_re hv0 hv1]
  intro q hq
  set S := p4DataHat ζ with hSdef
  obtain ⟨hw, -⟩ := hjet ζ hre (hnζ.symm ▸ hv2')
  have hqs1 : ‖S.qs‖ ≤ 1 := norm_p4DataHat_qs_le_one hre
  have hwq : ‖S.w * q‖ ≤ 1 / 2 := by
    rw [norm_mul]; nlinarith [norm_nonneg S.w, norm_nonneg q]
  have hwqs : ‖S.w * S.qs‖ ≤ 1 / 2 := by
    rw [norm_mul]; nlinarith [norm_nonneg S.w, norm_nonneg S.qs]
  have hlow1 : 1 / 2 ≤ ‖1 - S.w * q‖ := by
    have := norm_sub_norm_le (1 : ℂ) (S.w * q)
    rw [norm_one] at this; linarith
  have hlow2 : 1 / 2 ≤ ‖1 - S.w * S.qs‖ := by
    have := norm_sub_norm_le (1 : ℂ) (S.w * S.qs)
    rw [norm_one] at this; linarith
  have hne1 : 1 - S.w * q ≠ 0 := by
    intro h; rw [h, norm_zero] at hlow1; linarith
  have hne2 : 1 - S.w * S.qs ≠ 0 := by
    intro h; rw [h, norm_zero] at hlow2; linarith
  rw [P4Data.P_sub_h_eq_K16 S hne1 hne2]
  set F := FStarHat ζ with hF
  have hg1 : S.g1 = ((G1 : ℂ) * bCothHat ζ - 2) * Complex.exp F := rfl
  have hqsF : S.qs = Complex.exp (-F) := rfl
  have hexpmul : Complex.exp F * Complex.exp (-F) = 1 := by
    rw [← Complex.exp_add]; simp
  have hqsne : S.qs ≠ 0 := by rw [hqsF]; exact Complex.exp_ne_zero _
  set z : ℂ := q / S.qs with hz
  have hzq : q = S.qs * z := by rw [hz]; field_simp
  have e1 : S.g1 * (q - S.qs) = (ur : ℂ) * (z - 1) := by
    rw [hg1, hu]
    have : q = Complex.exp (-F) * z := by rw [← hqsF]; exact hzq
    rw [hqsF, this]
    linear_combination ((ur : ℂ) * (z - 1)) * hexpmul
  -- remainder terms
  set e : ℝ := ‖z - 1‖ with he
  have hqq : ‖q - S.qs‖ ≤ e := by
    have : q - S.qs = S.qs * (z - 1) := by linear_combination hzq
    rw [this, norm_mul]
    nlinarith [norm_nonneg (z - 1), norm_nonneg S.qs]
  have hqq0 : 0 ≤ ‖q - S.qs‖ := norm_nonneg _
  obtain ⟨hg2, hg3, hA4⟩ := hc ζ hre
  have hBC : ‖BC ζ‖ ^ 3 ≤ 8 * v ^ 3 := by
    have := norm_BC_le_two_mul hre
    rw [hnζ] at this
    calc ‖BC ζ‖ ^ 3 ≤ (2 * v) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) this 3
      _ = 8 * v ^ 3 := by ring
  have hr1' : ‖S.w * (q - S.qs) / (1 - S.w * S.qs)‖ ≤ ‖q - S.qs‖ := by
    rw [norm_div, div_le_iff₀ (by linarith), norm_mul]
    nlinarith [norm_nonneg S.w]
  have hr2' : ‖(1 : ℂ) / (1 - S.w * q)‖ ≤ 2 := by
    rw [norm_div, norm_one, div_le_iff₀ (by linarith)]
    linarith
  have hA4t : ‖S.A4 * (S.w * (q - S.qs) / (1 - S.w * S.qs)) ^ 2 * (1 / (1 - S.w * q))‖ ≤
      2 * (Cc * (8 * v ^ 3)) * ‖q - S.qs‖ ^ 2 := by
    rw [norm_mul, norm_mul, norm_pow]
    have hA : ‖S.A4‖ ≤ Cc * (8 * v ^ 3) := hA4.trans (mul_le_mul_of_nonneg_left hBC hCc.le)
    have hsq : ‖S.w * (q - S.qs) / (1 - S.w * S.qs)‖ ^ 2 ≤ ‖q - S.qs‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hr1' 2
    have h2' : ‖S.A4‖ * ‖S.w * (q - S.qs) / (1 - S.w * S.qs)‖ ^ 2 ≤
        (Cc * (8 * v ^ 3)) * ‖q - S.qs‖ ^ 2 :=
      mul_le_mul hA hsq (by positivity) (by positivity)
    have := mul_le_mul h2' hr2' (norm_nonneg _) (by positivity)
    exact this.trans_eq (by ring)
  have hg2t : ‖S.g2 * (q ^ 2 - S.qs ^ 2 - 2 * S.qs * (q - S.qs))‖ ≤
      (Cc * (8 * v ^ 3)) * ‖q - S.qs‖ ^ 2 := by
    have e : q ^ 2 - S.qs ^ 2 - 2 * S.qs * (q - S.qs) = (q - S.qs) ^ 2 := by ring
    rw [e, norm_mul, norm_pow]
    have hg : ‖S.g2‖ ≤ Cc * (8 * v ^ 3) := hg2.trans (mul_le_mul_of_nonneg_left hBC hCc.le)
    exact mul_le_mul_of_nonneg_right hg (by positivity)
  have hg3t : ‖S.g3 * (q ^ 3 - S.qs ^ 3 - 3 * S.qs ^ 2 * (q - S.qs))‖ ≤
      3 * ((Cc * (8 * v ^ 3)) * ‖q - S.qs‖ ^ 2) := by
    have e : q ^ 3 - S.qs ^ 3 - 3 * S.qs ^ 2 * (q - S.qs) = (q - S.qs) ^ 2 * (q + 2 * S.qs) := by
      ring
    have hq2 : ‖q + 2 * S.qs‖ ≤ 3 := by
      have := norm_add_le q (2 * S.qs)
      rw [norm_mul, Complex.norm_ofNat] at this
      linarith
    rw [e, norm_mul, norm_mul, norm_pow, mul_assoc]
    have hg : ‖S.g3‖ ≤ Cc * (8 * v ^ 3) := hg3.trans (mul_le_mul_of_nonneg_left hBC hCc.le)
    have h4 : ‖q - S.qs‖ ^ 2 * ‖q + 2 * S.qs‖ ≤ ‖q - S.qs‖ ^ 2 * 3 :=
      mul_le_mul_of_nonneg_left hq2 (by positivity)
    have := mul_le_mul hg h4 (by positivity) (by positivity)
    exact this.trans_eq (by ring)
  have hRn : ‖S.A4 * (S.w * (q - S.qs) / (1 - S.w * S.qs)) ^ 2 * (1 / (1 - S.w * q)) +
      (S.g2 * (q ^ 2 - S.qs ^ 2 - 2 * S.qs * (q - S.qs)) +
        S.g3 * (q ^ 3 - S.qs ^ 3 - 3 * S.qs ^ 2 * (q - S.qs)))‖ ≤ 48 * Cc * v ^ 3 * e ^ 2 := by
    have k1 := norm_add_le (S.A4 * (S.w * (q - S.qs) / (1 - S.w * S.qs)) ^ 2 * (1 / (1 - S.w * q)))
      (S.g2 * (q ^ 2 - S.qs ^ 2 - 2 * S.qs * (q - S.qs)) +
        S.g3 * (q ^ 3 - S.qs ^ 3 - 3 * S.qs ^ 2 * (q - S.qs)))
    have k2 := norm_add_le (S.g2 * (q ^ 2 - S.qs ^ 2 - 2 * S.qs * (q - S.qs)))
      (S.g3 * (q ^ 3 - S.qs ^ 3 - 3 * S.qs ^ 2 * (q - S.qs)))
    have hD2 : ‖q - S.qs‖ ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ hqq0 hqq 2
    have hpos : 0 ≤ Cc * (8 * v ^ 3) := by positivity
    have := mul_le_mul_of_nonneg_left hD2 hpos
    nlinarith only [k1, k2, hA4t, hg2t, hg3t, this]
  -- real part of the main term
  have hre1 : (S.g1 * (q - S.qs)).re = ur * (z - 1).re := by
    rw [e1, Complex.re_ofReal_mul]
  have hnz : ‖z - 1‖ ^ 2 = ‖z‖ ^ 2 - 2 * z.re + 1 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]; ring
  have hzre : (z - 1).re = (‖z‖ - 1) + (‖z‖ - 1) ^ 2 / 2 - e ^ 2 / 2 := by
    rw [Complex.sub_re, Complex.one_re, he, hnz]; ring
  have hRre := (Complex.re_le_norm _).trans hRn
  have hKur : 48 * Cc * v ^ 3 ≤ ur / 2 := by
    have h2 : 192 * Cc * v ≤ cg := by
      rw [le_div_iff₀ (by positivity)] at hvCc
      nlinarith only [hvCc, hv0]
    have h3 : 192 * Cc * v * v ^ 2 ≤ cg * v ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg v)
    have h4 : 48 * Cc * v ^ 3 = (192 * Cc * v * v ^ 2) / 4 := by ring
    linarith only [h3, h4, hur_lo]
  rw [add_assoc, Complex.add_re, hre1, hzre]
  have he2 : 0 ≤ e ^ 2 := sq_nonneg _
  nlinarith only [hRre, hKur, he2, mul_nonneg (sub_nonneg.2 hKur) he2]


/-! ### The near-tip slit cap -/

/-- Elementary: `0 < a ≤ A` gives `(e^a - 1) + (e^a - 1)²/2 ≤ K₀ a`, `K₀ = e^A (1 + e^A/2)`. -/
lemma exp_incr_le {a A : ℝ} (ha : 0 < a) (haA : a ≤ A) :
    (Real.exp a - 1) + (Real.exp a - 1) ^ 2 / 2 ≤ Real.exp A * (1 + Real.exp A / 2) * a := by
  have h1 : Real.exp a - 1 ≤ a * Real.exp a := by
    have := Real.add_one_le_exp (-a)
    rw [Real.exp_neg] at this
    have hpos := Real.exp_pos a
    have : (-a + 1) * Real.exp a ≤ 1 := by
      calc (-a + 1) * Real.exp a ≤ (Real.exp a)⁻¹ * Real.exp a :=
            mul_le_mul_of_nonneg_right this hpos.le
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    nlinarith
  have hEA : Real.exp a ≤ Real.exp A := Real.exp_le_exp.2 haA
  have hs0 : 0 ≤ Real.exp a - 1 := by linarith [Real.add_one_le_exp a]
  have hs1 : Real.exp a - 1 ≤ a * Real.exp A :=
    h1.trans (mul_le_mul_of_nonneg_left hEA ha.le)
  have hs2 : (Real.exp a - 1) ^ 2 ≤ (Real.exp a - 1) * Real.exp A := by
    rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hs0
  have hEp := Real.exp_pos A
  nlinarith [mul_le_mul_of_nonneg_right hs1 (by positivity : 0 ≤ 1 + Real.exp A / 2)]


/-- **Near-tip slit cap** (`eq:L-local-slit` for small `v`): there are `v₁ ∈ (0, 1/2]` and `C ≥ 0` such
that for every `κ ≤ κ_*`, `0 < Δ ≤ 1`, `0 < v ≤ v₁`, `t ≥ 0`, `θ`, the trial-radius quantity of
`IsSlitMajTrial (p4Fam Δ) κ Δ` is at most `C Δ² v²`. -/
theorem slit_trial_cap : ∃ v₁ C : ℝ, 0 < v₁ ∧ v₁ ≤ 1 / 2 ∧ 0 ≤ C ∧
    ∀ κ Δ : ℝ, κ ≤ kappaStar → 0 < Δ → Δ ≤ 1 → ∀ v : ℝ, 0 < v → v ≤ v₁ →
      ∀ t : ℝ, 0 ≤ t → ∀ θ : ℝ,
        ((p4Fam Δ).slitP v (Complex.exp (-(π : ℂ) / ((√(slitX (AOf κ Δ) v ^ 2 + Δ) + t : ℝ) : ℂ)) *
            Complex.exp ((θ : ℂ) * Complex.I)) - (p4Fam Δ).slitH v).re -
          2 * π * t ^ 2 / (√(slitX (AOf κ Δ) v ^ 2 + Δ) + t) ≤ C * Δ ^ 2 * v ^ 2 := by
  obtain ⟨v0, hv0, hv0h, hpt⟩ := slit_point_bound
  have hcg : 0 < cg := cg_pos
  have hξ := xiStar_pos
  have hπ := Real.pi_pos
  set ξ := xiStar with hξdef
  set Ec : ℝ := Real.exp (π / ξ) with hEc
  have hEc1 : 1 ≤ Ec := Real.one_le_exp (by positivity)
  set K0 : ℝ := Ec * (1 + Ec / 2) with hK0
  set Kc : ℝ := 2 * cg * K0 * (π / ξ ^ 2) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set Y0 : ℝ := Real.arsinh 2 / π + 1 / ξ with hY0
  have hY0pos : 0 < Y0 := by
    have : 0 ≤ Real.arsinh 2 := Real.arsinh_nonneg_iff.2 (by norm_num)
    have : 0 ≤ Real.arsinh 2 / π := by positivity
    have : 0 < 1 / ξ := by positivity
    linarith
  clear_value Y0 Kc K0 Ec ξ
  refine ⟨min v0 (1 / (Kc + 1)), Kc / ξ + Kc ^ 2 * Y0 / (4 * π),
    lt_min hv0 (by positivity), (min_le_left _ _).trans hv0h, by positivity, ?_⟩
  intro κ Δ hκ hΔ0 hΔ1 v hv hvle t ht θ
  have hvv0 : v ≤ v0 := hvle.trans (min_le_left _ _)
  have hvK : v ≤ 1 / (Kc + 1) := hvle.trans (min_le_right _ _)
  have hvhalf : v ≤ 1 / 2 := hvv0.trans hv0h
  have hv1 : v < 1 := by linarith
  obtain ⟨ur, hur_lo, hur_hi, hqsn, hbound⟩ := hpt v hv hvv0
  -- slit coordinates
  set x0 := slitX 1 v with hx0
  have hx0ξ : ξ ≤ x0 := by rw [hξdef]; exact xiStar_le_slitX_one hv.le hv1
  have hx0pos : 0 < x0 := lt_of_lt_of_le hξ hx0ξ
  set xA := slitX (AOf κ Δ) v with hxA
  have hxAx0 : xA ≤ x0 := slitX_mono_A hv.le hv1 (AOf_le_one hκ hΔ0.le)
  have hxA0 : 0 ≤ xA := by
    have : slitX 0 v ≤ slitX (AOf κ Δ) v := slitX_mono_A hv.le hv1 (AOf_nonneg κ Δ)
    refine le_trans ?_ this
    unfold slitX
    exact div_nonneg (Real.arsinh_nonneg_iff.2 (Real.sqrt_nonneg _)) hπ.le
  set y := √(xA ^ 2 + Δ) with hy
  have hy0 : 0 < y := Real.sqrt_pos.2 (by positivity)
  have hyle : y ≤ x0 + Δ / x0 := by
    rw [hy, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h1 : xA ^ 2 ≤ x0 ^ 2 := by nlinarith
    have h2 : Δ ≤ 2 * Δ := by linarith
    have : (x0 + Δ / x0) ^ 2 = x0 ^ 2 + 2 * Δ + (Δ / x0) ^ 2 := by field_simp; ring
    rw [this]
    nlinarith [sq_nonneg (Δ / x0)]
  have hyY0 : y ≤ Y0 := by
    have h1 : x0 ≤ Real.arsinh 2 / π := slitX_one_le hv.le hvhalf
    have h2 : Δ / x0 ≤ 1 / ξ := by
      calc Δ / x0 ≤ 1 / x0 := div_le_div_of_nonneg_right hΔ1 hx0pos.le
        _ ≤ 1 / ξ := one_div_le_one_div_of_le hξ hx0ξ
    linarith
  clear_value y xA x0
  set Y := y + t with hYdef
  have hYpos : 0 < Y := by positivity
  -- the point `q`
  set q : ℂ := Complex.exp (-(π : ℂ) / ((Y : ℝ) : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I) with hq
  have hqn : ‖q‖ = Real.exp (-(π / Y)) := by
    rw [hq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp]
    congr 1
    rw [Complex.div_ofReal_re]
    simp [neg_div]
  have hq1 : ‖q‖ ≤ 1 := by
    rw [hqn]; exact Real.exp_le_one_iff.2 (by have : 0 < π / Y := by positivity
                                              linarith)
  have hqs0 : 0 < ‖(p4Slit v).qs‖ := by rw [hqsn]; exact Real.exp_pos _
  have hzn : ‖q / (p4Slit v).qs‖ = Real.exp (π / x0 - π / Y) := by
    rw [norm_div, hqn, hqsn, ← Real.exp_sub]; congr 1; ring
  have hmain := hbound q hq1
  rw [hzn] at hmain
  -- unfold the family
  have hfam : ((p4Fam Δ).slitP v q - (p4Fam Δ).slitH v).re =
      Δ * ((p4Slit v).P q - (p4Slit v).h).re := by
    show ((Δ : ℂ) * (p4Slit v).P q - (Δ : ℂ) * (p4Slit v).h).re = _
    rw [← mul_sub, Complex.re_ofReal_mul]
  show ((p4Fam Δ).slitP v q - (p4Fam Δ).slitH v).re - 2 * π * t ^ 2 / Y ≤ _
  rw [hfam]
  set a : ℝ := π / x0 - π / Y with ha
  have hur0 : 0 ≤ ur := by
    have : 0 ≤ cg * v ^ 2 / 2 := by positivity
    linarith
  have hC0 : 0 ≤ Kc / ξ + Kc ^ 2 * Y0 / (4 * π) := by positivity
  have hD0 : 0 ≤ Δ ^ 2 * v ^ 2 := by positivity
  have htrial : 0 ≤ 2 * π * t ^ 2 / Y := by positivity
  by_cases hneg : a ≤ 0
  · have hE : Real.exp a ≤ 1 := Real.exp_le_one_iff.2 hneg
    have hE0 := Real.exp_pos a
    have hs : (Real.exp a - 1) + (Real.exp a - 1) ^ 2 / 2 ≤ 0 := by
      have h0 : (Real.exp a - 1) * (Real.exp a + 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have e : (Real.exp a - 1) + (Real.exp a - 1) ^ 2 / 2 = (Real.exp a - 1) * (Real.exp a + 1) / 2 := by
        ring
      rw [e]; linarith
    have h1 : ur * ((Real.exp a - 1) + (Real.exp a - 1) ^ 2 / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hur0 hs
    have h2 : Δ * ((p4Slit v).P q - (p4Slit v).h).re ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hΔ0.le (hmain.trans (by simpa using h1))
    have h5 : 0 ≤ (Kc / ξ + Kc ^ 2 * Y0 / (4 * π)) * Δ ^ 2 * v ^ 2 := by positivity
    linarith
  · push Not at hneg
    have haA : a ≤ π / ξ := by
      have : π / Y > 0 := by positivity
      have h2 : π / x0 ≤ π / ξ := div_le_div_of_nonneg_left hπ.le hξ hx0ξ
      linarith
    have hinc : (Real.exp a - 1) + (Real.exp a - 1) ^ 2 / 2 ≤ K0 * a := by
      have := exp_incr_le hneg haA
      rw [hK0, hEc]; exact this
    have hK0nn : 0 ≤ K0 := by rw [hK0]; positivity
    have hYx : x0 < Y := by
      by_contra hcon
      push Not at hcon
      have : π / x0 ≤ π / Y := div_le_div_of_nonneg_left hπ.le hYpos hcon
      linarith
    have hYle : Y ≤ x0 + Δ / x0 + t := by rw [hYdef]; linarith
    have ha2 : a ≤ π / ξ ^ 2 * (Δ / ξ + t) := by
      have e : a = π * (Y - x0) / (x0 * Y) := by rw [ha]; field_simp
      rw [e, div_le_iff₀ (by positivity)]
      have h3 : Δ / x0 ≤ Δ / ξ := div_le_div_of_nonneg_left hΔ0.le hξ hx0ξ
      have h4 : Y - x0 ≤ Δ / ξ + t := by linarith
      have h5 : ξ ^ 2 ≤ x0 * Y := by
        calc ξ ^ 2 = ξ * ξ := sq ξ
          _ ≤ x0 * Y := mul_le_mul hx0ξ (hx0ξ.trans hYx.le) hξ.le hx0pos.le
      have h6 : π * (Y - x0) ≤ π * (Δ / ξ + t) := mul_le_mul_of_nonneg_left h4 hπ.le
      calc π * (Y - x0) ≤ π * (Δ / ξ + t) := h6
        _ = π / ξ ^ 2 * (Δ / ξ + t) * ξ ^ 2 := by field_simp
        _ ≤ π / ξ ^ 2 * (Δ / ξ + t) * (x0 * Y) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
    have hsnn : 0 ≤ (Real.exp a - 1) + (Real.exp a - 1) ^ 2 / 2 := by
      have : 0 ≤ Real.exp a - 1 := by linarith [Real.add_one_le_exp a]
      positivity
    -- bound the increment
    have h1 : ur * ((Real.exp a - 1) + (Real.exp a - 1) ^ 2 / 2) ≤
        (2 * cg * v ^ 2) * (K0 * a) :=
      mul_le_mul hur_hi hinc hsnn (by positivity)
    have h2 : Δ * ((p4Slit v).P q - (p4Slit v).h).re ≤
        Δ * ((2 * cg * v ^ 2) * (K0 * a)) :=
      mul_le_mul_of_nonneg_left (hmain.trans h1) hΔ0.le
    have h3 : Δ * ((2 * cg * v ^ 2) * (K0 * a)) ≤
        Kc * Δ * v ^ 2 * (Δ / ξ + t) := by
      have := mul_le_mul_of_nonneg_left ha2 (by positivity : 0 ≤ Δ * (2 * cg * v ^ 2 * K0))
      calc Δ * ((2 * cg * v ^ 2) * (K0 * a)) = Δ * (2 * cg * v ^ 2 * K0) * a := by ring
        _ ≤ Δ * (2 * cg * v ^ 2 * K0) * (π / ξ ^ 2 * (Δ / ξ + t)) := this
        _ = Kc * Δ * v ^ 2 * (Δ / ξ + t) := by rw [hKc]; ring
    have hb : Kc * Δ * v ^ 2 ≤ π := by
      have hv2 : v ^ 2 ≤ v := by nlinarith only [hv, hv1]
      have hKv : Kc * v ≤ 1 := by
        rw [le_div_iff₀ (by positivity)] at hvK
        nlinarith only [hvK, hv]
      calc Kc * Δ * v ^ 2 ≤ Kc * 1 * v := by
            have : Kc * Δ * v ^ 2 ≤ Kc * 1 * v ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ1 hKc0) (sq_nonneg v)
            have : Kc * 1 * v ^ 2 ≤ Kc * 1 * v := mul_le_mul_of_nonneg_left hv2 (by positivity)
            linarith
        _ ≤ 1 := by linarith
        _ ≤ π := by linarith [Real.pi_gt_three]
    have hopt := trial_opt hy0 hyY0 hb ht
    have hv2 : v ^ 4 ≤ v ^ 2 := by
      have h1' : v ^ 2 ≤ 1 := by nlinarith only [hv, hv1]
      calc v ^ 4 = v ^ 2 * v ^ 2 := by ring
        _ ≤ v ^ 2 * 1 := mul_le_mul_of_nonneg_left h1' (sq_nonneg v)
        _ = v ^ 2 := mul_one _
    have hb2 : (Kc * Δ * v ^ 2) ^ 2 * Y0 / (4 * π) ≤ Kc ^ 2 * Y0 / (4 * π) * (Δ ^ 2 * v ^ 2) := by
      have : (Kc * Δ * v ^ 2) ^ 2 = Kc ^ 2 * Δ ^ 2 * v ^ 4 := by ring
      rw [this, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h7 : Kc ^ 2 * Δ ^ 2 * v ^ 4 ≤ Kc ^ 2 * Δ ^ 2 * v ^ 2 :=
        mul_le_mul_of_nonneg_left hv2 (by positivity)
      calc Kc ^ 2 * Δ ^ 2 * v ^ 4 * Y0 ≤ Kc ^ 2 * Δ ^ 2 * v ^ 2 * Y0 :=
            mul_le_mul_of_nonneg_right h7 hY0pos.le
        _ = Kc ^ 2 * Y0 * (Δ ^ 2 * v ^ 2) := by ring
    have e5 : Kc * Δ * v ^ 2 * (Δ / ξ + t) = Kc / ξ * (Δ ^ 2 * v ^ 2) + (Kc * Δ * v ^ 2) * t := by
      field_simp
    nlinarith only [h2, h3, hopt, hb2, e5]


/-! ### Clamping a slit majorant by the near-tip cap -/

/-- **Clamping a trial-radius majorant by the near-tip cap.** Given any `Tm` with
`IsSlitMajTrial (p4Fam Δ) κ Δ Tm` and `Tm/v²` interval-integrable on `[0,1]`, the function
`Tm' = min (Tm, C Δ² v²)` on `v ≤ v₁` (and `Tm` elsewhere) is again an `IsSlitMajTrial` witness with
`Tm' ≤ Tm`, `Tm'/v²` interval-integrable with no larger integral, and `Tm' v ≤ C Δ² v²` for
`0 < v ≤ v₁`. -/
theorem slit_clamp : ∃ v₁ C : ℝ, 0 < v₁ ∧ v₁ ≤ 1 / 2 ∧ 0 ≤ C ∧
    ∀ (κ Δ : ℝ) (Tm : ℝ → ℝ), κ ≤ kappaStar → 0 < Δ → Δ ≤ 1 →
      IsSlitMajTrial (p4Fam Δ) κ Δ Tm → IntervalIntegrable (fun v => Tm v / v ^ 2) volume 0 1 →
      ∃ Tm' : ℝ → ℝ, IsSlitMajTrial (p4Fam Δ) κ Δ Tm' ∧
        IntervalIntegrable (fun v => Tm' v / v ^ 2) volume 0 1 ∧
        (∀ v, Tm' v ≤ Tm v) ∧
        (∀ v : ℝ, 0 < v → v ≤ v₁ → Tm' v ≤ C * Δ ^ 2 * v ^ 2) ∧
        ∫ v in (0 : ℝ)..1, Tm' v / v ^ 2 ≤ ∫ v in (0 : ℝ)..1, Tm v / v ^ 2 := by
  obtain ⟨v₁, C, hv₁, hv₁h, hC, hcap⟩ := slit_trial_cap
  refine ⟨v₁, C, hv₁, hv₁h, hC, ?_⟩
  intro κ Δ Tm hκ hΔ0 hΔ1 hTm hint
  set Tm' : ℝ → ℝ := Set.piecewise (Set.Iic v₁) (fun v => min (Tm v) (C * Δ ^ 2 * v ^ 2)) Tm
    with hTm'
  have hle : ∀ v, Tm' v ≤ Tm v := by
    intro v
    by_cases h : v ≤ v₁
    · rw [hTm', Set.piecewise_eq_of_mem _ _ _ (Set.mem_Iic.2 h)]; exact min_le_left _ _
    · rw [hTm', Set.piecewise_eq_of_notMem _ _ _ (by simpa using h)]
  have hcapv : ∀ v : ℝ, 0 < v → v ≤ v₁ → Tm' v ≤ C * Δ ^ 2 * v ^ 2 := by
    intro v _ h
    rw [hTm', Set.piecewise_eq_of_mem _ _ _ (Set.mem_Iic.2 h)]; exact min_le_right _ _
  have hmaj : IsSlitMajTrial (p4Fam Δ) κ Δ Tm' := by
    intro v hv
    obtain ⟨h0, hT⟩ := hTm v hv
    refine ⟨?_, fun t ht θ => ?_⟩
    · by_cases h : v ≤ v₁
      · rw [hTm', Set.piecewise_eq_of_mem _ _ _ (Set.mem_Iic.2 h)]
        exact le_min h0 (by have := hv.1; positivity)
      · rw [hTm', Set.piecewise_eq_of_notMem _ _ _ (by simpa using h)]; exact h0
    · by_cases h : v ≤ v₁
      · rw [hTm', Set.piecewise_eq_of_mem _ _ _ (Set.mem_Iic.2 h)]
        exact le_min (hT t ht θ) (hcap κ Δ hκ hΔ0 hΔ1 v hv.1 h t ht θ)
      · rw [hTm', Set.piecewise_eq_of_notMem _ _ _ (by simpa using h)]; exact hT t ht θ
  have hnn : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ Tm' v := fun v hv => (hmaj v hv).1
  -- integrability
  have hf : IntegrableOn (fun v => Tm v / v ^ 2) (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hint
  have hmeas : AEMeasurable (fun v => Tm' v / v ^ 2) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    have h1 : AEMeasurable (fun v => Tm v / v ^ 2) (volume.restrict (Ioc (0 : ℝ) 1)) :=
      hf.aestronglyMeasurable.aemeasurable
    have h2 : AEMeasurable (fun v => min (Tm v / v ^ 2) (C * Δ ^ 2)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
      h1.min aemeasurable_const
    have h3 := h1.add ((h2.sub h1).indicator (measurableSet_Iic (a := v₁)))
    refine h3.congr ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun v hv => ?_)
    have hv2 : 0 < v ^ 2 := by have := hv.1; positivity
    beta_reduce
    by_cases h : v ≤ v₁
    · rw [Pi.add_apply, Set.indicator_of_mem (Set.mem_Iic.2 h), hTm',
        Set.piecewise_eq_of_mem _ _ _ (Set.mem_Iic.2 h)]
      simp only [Pi.sub_apply]
      have e : C * Δ ^ 2 * v ^ 2 / v ^ 2 = C * Δ ^ 2 := by
        have hvne : v ≠ 0 := hv.1.ne'
        field_simp
      rw [add_sub_cancel, ← min_div_div_right hv2.le, e]
    · rw [Pi.add_apply, Set.indicator_of_notMem (by simpa using h), hTm',
        Set.piecewise_eq_of_notMem _ _ _ (by simpa using h)]
      simp
  have hint' : IntegrableOn (fun v => Tm' v / v ^ 2) (Ioc 0 1) volume := by
    refine Integrable.mono' hf hmeas.aestronglyMeasurable ?_
    have hne1 : ∀ᵐ v ∂(volume.restrict (Ioc (0 : ℝ) 1)), v ≠ 1 :=
      ae_restrict_of_ae (by simp [ae_iff])
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun v hv => hv), hne1] with v hv hv1
    have hv2 : 0 < v ^ 2 := by have := hv.1; positivity
    have h0 : 0 ≤ Tm' v := hnn v ⟨hv.1, lt_of_le_of_ne hv.2 hv1⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 hv2.le)]
    exact div_le_div_of_nonneg_right (hle v) hv2.le
  refine ⟨Tm', hmaj, (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hint', hle,
    hcapv, ?_⟩
  refine intervalIntegral.integral_mono_on zero_le_one
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hint') hint fun v hv => ?_
  exact div_le_div_of_nonneg_right (hle v) (sq_nonneg v)


/-- **`B_S = O(Δ²)` from `k1_slit`** (`spinnotes:L3a`, with `eq:L-local-slit` near the tip): for
`κ ∈ [κ_* - 10⁻⁴, κ_*]`, `0 < Δ ≤ 1/20000`, `κ_* - κ ≤ Δ`, the `k1_slit` witness can be replaced by
`Tm'` with `IsSlitMajTrial (p4Fam Δ) κ Δ Tm'`, the same integral budget `(2/π) ∫ Tm'/v² ≤ 10.94 Δ²`,
and the pointwise cap `Tm' v ≤ C Δ² v²` (hence `Tm' v / v² ≤ C Δ²`) on `0 < v ≤ v₁`, so
`B_S = sup_{0<v≤v₁} Tm'/v² + ∫ Tm'/v² ≤ (C + 5.47 π) Δ²`; `v₁, C` do not depend on `κ, Δ`. -/
theorem slit_clamp_k1 (E : SpinZEnclosures) : ∃ v₁ C : ℝ, 0 < v₁ ∧ v₁ ≤ 1 / 2 ∧ 0 ≤ C ∧
    ∀ κ ∈ Icc (kappaStar - 1 / 10000) kappaStar, ∀ Δ : ℝ, 0 < Δ → kappaStar - κ ≤ Δ →
      Δ ≤ 1 / 20000 → ∃ Tm' : ℝ → ℝ, IsSlitMajTrial (p4Fam Δ) κ Δ Tm' ∧
        IntervalIntegrable (fun v => Tm' v / v ^ 2) volume 0 1 ∧
        2 / π * ∫ v in (0 : ℝ)..1, Tm' v / v ^ 2 ≤ 1094 / 100 * Δ ^ 2 ∧
        (∀ v : ℝ, 0 < v → v ≤ v₁ → Tm' v ≤ C * Δ ^ 2 * v ^ 2) := by
  obtain ⟨v₁, C, hv₁, hv₁h, hC, hcl⟩ := slit_clamp
  refine ⟨v₁, C, hv₁, hv₁h, hC, fun κ hκ Δ hΔ0 hδΔ hΔ1 => ?_⟩
  obtain ⟨Tm, hTm, hTi, hTb⟩ := E.k1_slit κ hκ Δ hΔ0 hδΔ hΔ1
  obtain ⟨Tm', hmaj, hint, hle, hcap, hI⟩ :=
    hcl κ Δ Tm hκ.2 hΔ0 (by linarith) hTm hTi
  refine ⟨Tm', hmaj, hint, ?_, hcap⟩
  have : 0 ≤ 2 / π := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hI this]

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.slit_trial_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slit_trial_cap

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.slit_point_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slit_point_bound

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.slit_clamp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slit_clamp

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.slit_clamp_k1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slit_clamp_k1

end FormalResearch.ModularBootstrap.Spin.SpinZ
