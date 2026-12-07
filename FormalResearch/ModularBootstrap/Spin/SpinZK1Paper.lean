module

public import FormalResearch.ModularBootstrap.Spin.SpinZK1Literal
public import FormalResearch.ModularBootstrap.Spin.SpinZP4Identities

/-!
# SPIN-Z: Lemma K.1 (`spinnotes:K1`) in the paper's form

Paper II, `CFT/modular_bootstrap/paper/spinning_integer_exact_slope.tex`, Lemma K.1 (`spinnotes:K1`).
Everything is assembled from the declarations of `SpinZK1Growth`, `SpinZEqK13`, `SpinZP4Identities`,
`SpinZK1Slit` and `SpinZK1Literal`; the hypothesis of K.1 is `K1PosHyp` (the positivity of `Re e_a` on the
slit and the strip edge, certified in `spinnotes:K4`(1); the field `k1_pos` of `SpinZEnclosures`).

* `cornerDist`, `cap_L_asymp`: the cap equivalence `L ≍ R` of K.1(1).
* `spinZ_K1_paper`: K.1(1)-(4).
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-! ### The cap equivalence `L ≍ R` (`spinnotes:K1`(1)) -/

section Cap

/-- The distance from `ζ` to the nearer corner `±i`; `L(ζ) = 1 + |log cornerDist ζ|` is the paper's
`L(ζ) = 1 + |log |ζ ∓ i||` of `eq:K11`. -/
noncomputable def cornerDist (ζ : ℂ) : ℝ := min ‖ζ - Complex.I‖ ‖ζ + Complex.I‖

lemma norm_sq_add_one_eq (ζ : ℂ) : ‖ζ ^ 2 + 1‖ = ‖ζ - Complex.I‖ * ‖ζ + Complex.I‖ := by
  rw [← norm_mul]; congr 1; ring_nf; rw [Complex.I_sq]; ring

lemma cornerDist_facts (ζ : ℂ) (hpos : 0 < ‖ζ ^ 2 + 1‖) :
    0 < cornerDist ζ ∧ cornerDist ζ ≤ ‖ζ ^ 2 + 1‖ ∧
      ‖ζ ^ 2 + 1‖ ≤ cornerDist ζ * (cornerDist ζ + 2) := by
  have h2 : ‖(2 : ℂ) * Complex.I‖ = 2 := by simp
  have hsum : ‖(ζ + Complex.I) - (ζ - Complex.I)‖ = 2 := by
    rw [show (ζ + Complex.I) - (ζ - Complex.I) = 2 * Complex.I by ring, h2]
  have hA := norm_sub_le (ζ + Complex.I) (ζ - Complex.I)
  have hB := abs_norm_sub_norm_le (ζ + Complex.I) (ζ - Complex.I)
  rw [hsum] at hA hB
  have hq := norm_sq_add_one_eq ζ
  have hn1 : 0 ≤ ‖ζ - Complex.I‖ := norm_nonneg _
  have hn2 : 0 ≤ ‖ζ + Complex.I‖ := norm_nonneg _
  have hdpos : 0 < cornerDist ζ := by
    unfold cornerDist
    have h1 : 0 < ‖ζ - Complex.I‖ := by
      by_contra h; have : ‖ζ - Complex.I‖ = 0 := le_antisymm (not_lt.mp h) hn1
      rw [hq, this] at hpos; simp at hpos
    have h2 : 0 < ‖ζ + Complex.I‖ := by
      by_contra h; have : ‖ζ + Complex.I‖ = 0 := le_antisymm (not_lt.mp h) hn2
      rw [hq, this] at hpos; simp at hpos
    exact lt_min h1 h2
  refine ⟨hdpos, ?_, ?_⟩
  · unfold cornerDist at *
    rw [hq]
    rcases le_total ‖ζ - Complex.I‖ ‖ζ + Complex.I‖ with h | h
    · rw [min_eq_left h]
      have : 1 ≤ ‖ζ + Complex.I‖ := by linarith
      nlinarith
    · rw [min_eq_right h]
      have : 1 ≤ ‖ζ - Complex.I‖ := by linarith
      nlinarith
  · unfold cornerDist at *
    rw [hq]
    rcases le_total ‖ζ - Complex.I‖ ‖ζ + Complex.I‖ with h | h
    · rw [min_eq_left h]
      have h3 : ‖ζ + Complex.I‖ ≤ ‖ζ - Complex.I‖ + 2 := by
        have := (abs_le.mp hB).2; linarith
      nlinarith
    · rw [min_eq_right h]
      have h3 : ‖ζ - Complex.I‖ ≤ ‖ζ + Complex.I‖ + 2 := by
        have := (abs_le.mp hB).1; linarith
      nlinarith

lemma cosh_norm_sq (w : ℂ) : ‖Complex.cosh w‖ ^ 2 = Real.sinh w.re ^ 2 + Real.cos w.im ^ 2 := by
  have hs : Complex.cosh w =
      ((Real.cosh w.re * Real.cos w.im : ℝ) : ℂ) +
        ((Real.sinh w.re * Real.sin w.im : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im w]
    rw [Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hre : (Complex.cosh w).re = Real.cosh w.re * Real.cos w.im := by
    rw [hs]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re,
      Complex.I_im]
    ring
  have him : (Complex.cosh w).im = Real.sinh w.re * Real.sin w.im := by
    rw [hs]
    simp only [Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im]
    ring
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  nlinarith [Real.cosh_sq w.re, Real.sin_sq_add_cos_sq w.im]

lemma cap_q_bounds {bt Abar : ℝ} (hbt : 0 < bt) (hA : aOfBt bt ≤ Abar) {b : ℂ}
    (hb : b ∈ slitStrip bt) (hR : 1 ≤ |b.re|) :
    Real.exp (-(2 * π * |b.re|)) ≤ ‖zetaB (aOfBt bt) b ^ 2 + 1‖ ∧
    ‖zetaB (aOfBt bt) b ^ 2 + 1‖ ≤ 16 * (1 + Abar) * Real.exp (-(2 * π * |b.re|)) := by
  have hA0 : 0 < aOfBt bt := aOfBt_pos hbt
  have hc_pos : 0 < ‖Complex.cosh ((π : ℂ) * b)‖ := norm_pos_iff.mpr (cosh_ne_zero hb.1)
  have hq : ‖zetaB (aOfBt bt) b ^ 2 + 1‖ = (1 + aOfBt bt) / ‖Complex.cosh ((π : ℂ) * b)‖ ^ 2 := by
    rw [zetaB_sq_add_one hb, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < 1 + aOfBt bt)]
  have hre : ((π : ℂ) * b).re = π * b.re := by simp
  have him : ((π : ℂ) * b).im = π * b.im := by simp
  have hcs := cosh_norm_sq ((π : ℂ) * b)
  rw [hre, him] at hcs
  set R := |b.re| with hRdef
  have hsinh_sq : Real.sinh (π * b.re) ^ 2 = Real.sinh (π * R) ^ 2 := by
    rcases abs_cases b.re with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [hRdef, h1]
    · rw [hRdef, h1, mul_neg, Real.sinh_neg, neg_sq]
  have hcos := Real.cos_sq_le_one (π * b.im)
  have hup : ‖Complex.cosh ((π : ℂ) * b)‖ ^ 2 ≤ Real.exp (2 * π * R) := by
    rw [hcs, hsinh_sq]
    have h1 : Real.sinh (π * R) ^ 2 + 1 = Real.cosh (π * R) ^ 2 := by
      nlinarith [Real.cosh_sq (π * R)]
    have h2 : Real.cosh (π * R) ≤ Real.exp (π * R) := by
      rw [Real.cosh_eq]
      have : Real.exp (-(π * R)) ≤ Real.exp (π * R) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, abs_nonneg b.re])
      linarith
    have h3 : Real.exp (π * R) ^ 2 = Real.exp (2 * π * R) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h4 := pow_le_pow_left₀ (Real.cosh_pos _).le h2 2
    nlinarith
  have hlow : Real.exp (π * R) ^ 2 / 16 ≤ ‖Complex.cosh ((π : ℂ) * b)‖ ^ 2 := by
    rw [hcs, hsinh_sq]
    have hx : 1 ≤ π * R := by nlinarith [Real.pi_gt_three]
    have hE : 2 ≤ Real.exp (π * R) := by
      have := Real.add_one_le_exp (π * R); linarith
    have hEinv : Real.exp (-(π * R)) = (Real.exp (π * R))⁻¹ := Real.exp_neg _
    have hsh : Real.exp (π * R) / 4 ≤ Real.sinh (π * R) := by
      rw [Real.sinh_eq, hEinv]
      have : (Real.exp (π * R))⁻¹ ≤ Real.exp (π * R) / 2 := by
        rw [inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
        rw [div_le_iff₀ (Real.exp_pos _)]
        nlinarith
      linarith
    have h5 : (Real.exp (π * R) / 4) ^ 2 ≤ Real.sinh (π * R) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsh 2
    nlinarith [sq_nonneg (Real.cos (π * b.im))]
  have hexp2 : Real.exp (π * R) ^ 2 = Real.exp (2 * π * R) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hexpneg : Real.exp (-(2 * π * R)) = (Real.exp (2 * π * R))⁻¹ := Real.exp_neg _
  have hE2pos := Real.exp_pos (2 * π * R)
  constructor
  · rw [hq, hexpneg, inv_eq_one_div, div_le_div_iff₀ hE2pos (by positivity)]
    nlinarith
  · rw [hq, hexpneg, div_le_iff₀ (by positivity)]
    have : (1 + aOfBt bt) ≤ 1 + Abar := by linarith
    rw [hexp2] at hlow
    have hAb : 0 ≤ 1 + Abar := by linarith
    have hK : 16 * (1 + Abar) * (Real.exp (2 * π * R))⁻¹ *
        ‖Complex.cosh ((π : ℂ) * b)‖ ^ 2 ≥ 16 * (1 + Abar) * (Real.exp (2 * π * R))⁻¹ *
        (Real.exp (2 * π * R) / 16) := by
      gcongr
    have : 16 * (1 + Abar) * (Real.exp (2 * π * R))⁻¹ * (Real.exp (2 * π * R) / 16) = 1 + Abar := by
      field_simp
    nlinarith

/-- **`L ≍ R` on the vertical end-caps** (`spinnotes:K1`(1), end of the proof of `eq:K11`): for
`bt` with `aOfBt bt ≤ Abar` (uniformly for `bt` in a compact positive interval) and `b` in the slit
strip with `|Re b| = R ≥ R_0`, the point `ζ_{bt}(b)` lies within `1/4` of a corner `±i` and
`L(ζ) = 1 + |log |ζ ∓ i||` satisfies `c R ≤ L ≤ C R`. -/
theorem cap_L_asymp (Abar : ℝ) :
    ∃ R₀ c C : ℝ, 0 < R₀ ∧ 0 < c ∧ 0 < C ∧ ∀ {bt : ℝ}, 0 < bt → aOfBt bt ≤ Abar →
      ∀ {b : ℂ}, b ∈ slitStrip bt → R₀ ≤ |b.re| →
        cornerDist (zetaB (aOfBt bt) b) ≤ 1 / 4 ∧
        c * |b.re| ≤ 1 + |Real.log (cornerDist (zetaB (aOfBt bt) b))| ∧
        1 + |Real.log (cornerDist (zetaB (aOfBt bt) b))| ≤ C * |b.re| := by
  set K : ℝ := 16 * (1 + max Abar 0) with hK
  have hK16 : 16 ≤ K := by
    have := le_max_right Abar 0; rw [hK]; linarith
  have hKpos : 0 < K := by linarith
  have hlogK : 0 < Real.log K := Real.log_pos (by linarith)
  refine ⟨max 1 (Real.log (4 * K) / π), π, 3 * π, lt_max_of_lt_left one_pos, Real.pi_pos,
    by positivity, fun {bt} hbt hA {b} hb hR => ?_⟩
  have hR1 : 1 ≤ |b.re| := le_trans (le_max_left _ _) hR
  have hRlog : Real.log (4 * K) ≤ π * |b.re| := by
    have := le_trans (le_max_right _ _) hR
    have h2 := (div_le_iff₀ Real.pi_pos).mp this
    linarith [mul_comm π |b.re|]
  obtain ⟨hql, hqu⟩ := cap_q_bounds hbt (hA.trans (le_max_left Abar 0)) hb hR1
  set ζ := zetaB (aOfBt bt) b with hζ
  set q := ‖ζ ^ 2 + 1‖ with hqdef
  have hqpos : 0 < q := lt_of_lt_of_le (Real.exp_pos _) hql
  have hqsmall : q ≤ 1 / 4 := by
    refine hqu.trans ?_
    have : Real.exp (-(2 * π * |b.re|)) ≤ (4 * K)⁻¹ := by
      rw [← Real.exp_log (by positivity : 0 < 4 * K), ← Real.exp_neg]
      refine Real.exp_le_exp.mpr ?_
      have := Real.log_pos (by linarith : (1 : ℝ) < 4 * K)
      nlinarith [Real.pi_gt_three]
    calc K * Real.exp (-(2 * π * |b.re|)) ≤ K * (4 * K)⁻¹ := by gcongr
      _ = 1 / 4 := by field_simp
  obtain ⟨hdpos, hdq, hqd⟩ := cornerDist_facts ζ hqpos
  have hd4 : cornerDist ζ ≤ 1 / 4 := hdq.trans hqsmall
  have hq3 : q ≤ 3 * cornerDist ζ := by nlinarith
  have hlogq_lo : -(2 * π * |b.re|) ≤ Real.log q := by
    have := Real.log_le_log (Real.exp_pos _) hql
    rwa [Real.log_exp] at this
  have hlogq_hi : Real.log q ≤ Real.log K - 2 * π * |b.re| := by
    have := Real.log_le_log hqpos hqu
    rwa [Real.log_mul hKpos.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have hlogd_hi : Real.log (cornerDist ζ) ≤ Real.log q := Real.log_le_log hdpos hdq
  have hlogd_lo : Real.log q - Real.log 3 ≤ Real.log (cornerDist ζ) := by
    have := Real.log_le_log hqpos hq3
    rwa [Real.log_mul (by norm_num) hdpos.ne'] at this |> fun h => by linarith
  have hlogd_neg : Real.log (cornerDist ζ) < 0 := Real.log_neg hdpos (by linarith)
  have habs : |Real.log (cornerDist ζ)| = -Real.log (cornerDist ζ) := abs_of_neg hlogd_neg
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
  have hlogK' : Real.log K ≤ π * |b.re| := by
    have : Real.log K ≤ Real.log (4 * K) := Real.log_le_log hKpos (by linarith)
    linarith
  have hpiR : π ≤ π * |b.re| := by nlinarith [Real.pi_pos]
  refine ⟨hd4, ?_, ?_⟩
  · rw [habs]; nlinarith [Real.pi_gt_three]
  · rw [habs]; nlinarith [Real.pi_gt_three]

end Cap

/-! ### `eq:K11` at both corners -/

/-- **`eq:K11`** (`spinnotes:K1`(1)) at both corners `±i`, in the paper's `L(ζ) = 1 + |log |ζ ∓ i||`
(here `L = 1 + |log (cornerDist ζ)|`): `Re F_* ≥ c/L`, `|1 - q_*| ≤ C/L`, `Re e_a ≥ c/L²`. -/
theorem K1_corner_bounds (hk : K1PosHyp) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ζ : ℂ, 0 < ζ.re → cornerDist ζ ≤ 1 / 4 →
      c / (1 + |Real.log (cornerDist ζ)|) ≤ (FStarHat ζ).re ∧
      ‖1 - Complex.exp (-FStarHat ζ)‖ ≤ C / (1 + |Real.log (cornerDist ζ)|) ∧
      c / (1 + |Real.log (cornerDist ζ)|) ^ 2 ≤ (eaHat ζ).re := by
  obtain ⟨c1, hc1, h1⟩ := FStarHat_re_corner_lower
  obtain ⟨c2, hc2, h2⟩ := eaHat_re_corner_lower hk
  obtain ⟨C, hC, h3⟩ := norm_one_sub_qsHat_corner_le
  have hL1 : ∀ x : ℝ, 1 ≤ 1 + |x| := fun x => by linarith [abs_nonneg x]
  refine ⟨min c1 c2, C, lt_min hc1 hc2, hC, fun ζ hre hd => ?_⟩
  -- the case of the corner `-i`
  have key : ∀ ζ : ℂ, 0 < ζ.re → ‖ζ + Complex.I‖ ≤ 1 / 4 →
      min c1 c2 / (1 + |Real.log ‖ζ + Complex.I‖|) ≤ (FStarHat ζ).re ∧
      ‖1 - Complex.exp (-FStarHat ζ)‖ ≤ C / (1 + |Real.log ‖ζ + Complex.I‖|) ∧
      min c1 c2 / (1 + |Real.log ‖ζ + Complex.I‖|) ^ 2 ≤ (eaHat ζ).re := by
    intro ζ hre hr
    have him : ζ.im ≤ 0 := by
      have : |ζ.im + 1| ≤ 1 / 4 := by
        have := Complex.abs_im_le_norm (ζ + Complex.I)
        simpa using this.trans hr
      have := (abs_le.mp this).2; linarith
    have hne : ζ ≠ -Complex.I := by
      rintro rfl; simp at hre
    refine ⟨?_, h3 ζ ⟨hre.le, him⟩ hne hr, ?_⟩
    · exact (div_le_div_of_nonneg_right (min_le_left _ _) (by linarith [hL1 (Real.log ‖ζ + Complex.I‖)])).trans
        (h1 ζ hre hr)
    · refine (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans (h2 ζ hre hr)
  unfold cornerDist at hd ⊢
  rcases le_total ‖ζ - Complex.I‖ ‖ζ + Complex.I‖ with hle | hle
  · -- nearer to `+i`: conjugate
    rw [min_eq_left hle] at hd ⊢
    have hconj : ‖starRingEnd ℂ ζ + Complex.I‖ = ‖ζ - Complex.I‖ := by
      rw [← Complex.norm_conj (ζ - Complex.I)]; simp
    have hre' : 0 < (starRingEnd ℂ ζ).re := by simpa using hre
    obtain ⟨a1, a2, a3⟩ := key (starRingEnd ℂ ζ) hre' (hconj ▸ hd)
    rw [hconj] at a1 a2 a3
    have hF := FStarHat_conj hre.le
    have hE := eaHat_conj hre.le
    rw [hF, Complex.conj_re] at a1
    rw [hE, Complex.conj_re] at a3
    have e : 1 - Complex.exp (-(starRingEnd ℂ) (FStarHat ζ)) =
        starRingEnd ℂ (1 - Complex.exp (-FStarHat ζ)) := by
      rw [map_sub, map_one, ← Complex.exp_conj, map_neg]
    rw [hF, e, Complex.norm_conj] at a2
    exact ⟨a1, a2, a3⟩
  · rw [min_eq_right hle] at hd ⊢
    exact key ζ hre hd

/-! ### Lemma K.1 -/

/-- **Lemma K.1 (`spinnotes:K1`), `spinning_integer_exact_slope.tex`**, under its hypothesis
`K1PosHyp` (`Re e_a > 0` on the slit and the strip edge, with the stated tail bounds; certified in
`spinnotes:K4`(1)).  The symbol `P_4(q; ζ)` is `(p4DataHat ζ).P`, `e_a = eaHat`, `F_* = FStarHat`,
`q_* = exp(-F_*)`, `w = exp(-e_a)`, `W_4 = (p4DataHat ζ).W`, `m_n = multCoeff (a Δ) P`, `M[Φ]` the
`muPlus`-integral of `|Φ|`, and `S*_slit = p4SlitSstar` (the literal infimum over radii).

(1) `e_a` is holomorphic on `{Re ζ > 0}`, bounded and continuous on `{Re ζ ≥ 0}`, `e_a(±i) = 0`,
`e_a → e_a(∞) > 0`; `Re F_* > 0`, `|q_*| < 1`, `Re e_a > 0`, `|w| < 1` on `{Re ζ > 0}` and on every
`Ω_{b_t}`; the corner bounds `eq:K11` at both corners; and `L ≍ R` on the vertical end-caps (uniformly
for `A = sinh²(π b_t)` bounded).
(2) `eq:K12` (`ℓ¹` norm of the Taylor coefficients `≤ W_4`), `W_4(ζ_{b_t}(b)) = O(1 + |Re b|)` uniformly in
`b_t`, `eq:K13` (forward and inverse), and the strip-edge bound `eq:K14` (the concrete instance at the edge
point).
(3) `eq:K15` with `S*_slit` as defined by the paper: the weighted slit integral is at most
`C₄' (1 + √u₀) a³ M[Φ]`, `u₀ = k/a` (integrability included).
(4) `eq:K16`, `eq:K17`, and the exact inversion `Σ_k m_k^{(-1)} F^{(M_4, k)} = H` on `Ω_{b_t}`.

The collar clause of (4) (`M_4^{-1}` holomorphic on `|q| < 1/w_max`) is the Cauchy-radius input of
`SpinZMultiplierLocal` / `exists_local_cauchy_bound_p4DataHat`, not restated. -/
theorem spinZ_K1_paper (hk : K1PosHyp) :
    -- (1)
    (DifferentiableOn ℂ eaHat {ζ : ℂ | 0 < ζ.re} ∧ ContinuousOn eaHat {ζ : ℂ | 0 ≤ ζ.re} ∧
      (∃ C : ℝ, ∀ ζ : ℂ, 0 ≤ ζ.re → ‖eaHat ζ‖ ≤ C) ∧
      eaHat Complex.I = 0 ∧ eaHat (-Complex.I) = 0 ∧
      Tendsto eaHat (Filter.comap norm atTop ⊓ 𝓟 {ζ : ℂ | 0 ≤ ζ.re}) (𝓝 ((eaInfty : ℝ) : ℂ)) ∧
      0 < eaInfty ∧
      (∀ ζ : ℂ, 0 < ζ.re → 0 < (FStarHat ζ).re ∧ ‖Complex.exp (-FStarHat ζ)‖ < 1 ∧
        0 < (eaHat ζ).re ∧ ‖(p4DataHat ζ).w‖ < 1) ∧
      (∀ {bt : ℝ}, 0 < bt → ∀ {b : ℂ}, b ∈ slitStrip bt →
        0 < (eaHat (zetaB (aOfBt bt) b)).re ∧ ‖(p4DataHat (zetaB (aOfBt bt) b)).w‖ < 1) ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ζ : ℂ, 0 < ζ.re → cornerDist ζ ≤ 1 / 4 →
        c / (1 + |Real.log (cornerDist ζ)|) ≤ (FStarHat ζ).re ∧
        ‖1 - Complex.exp (-FStarHat ζ)‖ ≤ C / (1 + |Real.log (cornerDist ζ)|) ∧
        c / (1 + |Real.log (cornerDist ζ)|) ^ 2 ≤ (eaHat ζ).re) ∧
      (∀ Abar : ℝ, ∃ R₀ c C : ℝ, 0 < R₀ ∧ 0 < c ∧ 0 < C ∧ ∀ {bt : ℝ}, 0 < bt → aOfBt bt ≤ Abar →
        ∀ {b : ℂ}, b ∈ slitStrip bt → R₀ ≤ |b.re| →
          cornerDist (zetaB (aOfBt bt) b) ≤ 1 / 4 ∧
          c * |b.re| ≤ 1 + |Real.log (cornerDist (zetaB (aOfBt bt) b))| ∧
          1 + |Real.log (cornerDist (zetaB (aOfBt bt) b))| ≤ C * |b.re|)) ∧
    -- (2)
    ((∀ S : P4Data, ‖S.w‖ < 1 → ‖S.qs‖ ≤ 1 → ∑' r, ‖S.taylorCoeff r‖ ≤ S.W) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ {bt : ℝ}, 0 < bt → ∀ {b : ℂ}, b ∈ slitStrip bt →
        (p4DataHat (zetaB (aOfBt bt) b)).W ≤ C * (1 + |b.re|)) ∧
      (∀ S : P4Data, ‖S.w‖ < 1 → ‖S.qs‖ ≤ 1 → ∀ a Δ : ℝ,
        ∑' n, ‖multCoeff (a * Δ) S.P n‖ ≤ Real.exp (|a * Δ| * S.W) ∧
        ∑' n, ‖multCoeff (-(a * Δ)) S.P n‖ ≤ Real.exp (|a * Δ| * S.W)) ∧
      (∃ C4 : ℝ, 0 < C4 ∧
        ∀ {A a : ℝ} {N μ j k : ℕ} {Φ : ℝ × ℝ → ℝ} {s : ℝ},
          0 ≤ A → 100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ → (j : ℝ) / (2 * a) ≤ 2 / 25 →
          SpinTestClass a Φ → s ∈ Ioo (0 : ℝ) 1 →
          let u : ℝ := edgeU A s
          let Δ : ℝ := (j : ℝ) / (2 * a)
          let Eeff : ℝ := max (eRawOf (fun q => (Δ : ℂ) * (p4Edge s).P q) u Δ)
            (Δ * (p4Edge s).W - gammaK)
          ‖multSlice a Φ N μ j k (multCoeff (a * Δ) (p4Edge s).P) ((u : ℂ) + Complex.I / 2)‖ ≤
            C4 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 3 * (1 + u) ^ 4 * Real.log (2 + a) *
              Real.exp (a * Eeff) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a))) ∧
    -- (3)
    (∀ {bt_lo : ℝ}, 0 < bt_lo → ∃ C : ℝ, 0 < C ∧ ∀ {bt a : ℝ}, bt_lo ≤ bt → 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) ≤ 1 →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      let Δ : ℝ := (j : ℝ) / (2 * a)
      let f : ℝ → ℝ := fun x =>
        ‖p4SlitSlice bt a Φ N μ j k x‖ *
          (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) *
          Real.exp (-a * p4SlitSstar bt Δ ((k : ℝ) / a) x)
      IntegrableOn f (Ioi bt) ∧
      ∫ x in Ioi bt, f x ≤
        C * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 3 *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) ∧
    -- (4)
    ((∀ (S : P4Data) {q : ℂ}, 1 - S.w * q ≠ 0 → 1 - S.w * S.qs ≠ 0 →
        S.P q - S.h = S.g1 * (q - S.qs) +
          S.A4 * (S.w * (q - S.qs) / (1 - S.w * S.qs)) ^ 2 * (1 / (1 - S.w * q)) +
          (S.g2 * (q ^ 2 - S.qs ^ 2 - 2 * S.qs * (q - S.qs)) +
            S.g3 * (q ^ 3 - S.qs ^ 3 - 3 * S.qs ^ 2 * (q - S.qs)))) ∧
      (∀ (S : P4Data) {q : ℂ}, 1 - S.w * S.qs ≠ 0 →
        S.P q - S.h = (S.g1 - S.A4 * S.w / (1 - S.w * S.qs) ^ 2) * (q - S.qs) +
          S.A4 * S.w * q / (1 - S.w * q) - S.A4 * S.w * S.qs / (1 - S.w * S.qs) +
          (S.g2 * (q ^ 2 - S.qs ^ 2 - 2 * S.qs * (q - S.qs)) +
            S.g3 * (q ^ 3 - S.qs ^ 3 - 3 * S.qs ^ 2 * (q - S.qs)))) ∧
      (∀ {bt a : ℝ}, 0 < bt → 100 ≤ a → ∀ {N μ j : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ →
        ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ {b : ℂ}, b ∈ slitStrip bt →
        let Δ : ℝ := (j : ℝ) / (2 * a)
        ∑' k : ℕ, multCoeff (-(a * Δ)) (p4DataHat (zetaB (aOfBt bt) b)).P k *
            p4MultSlice bt a Φ N μ j k b = h8F a Φ N μ j b)) := by
  refine ⟨⟨eaHat_differentiableOn, eaHat_continuousOn, eaHat_bdd, eaHat_I, eaHat_neg_I,
    eaHat_tendsto_infty, eaInfty_pos, ?_, ?_, K1_corner_bounds hk, fun Abar => cap_L_asymp Abar⟩,
    ⟨fun S hw hqs => S.tsum_norm_taylorCoeff_le_W hw hqs, p4DataHat_W_zetaB_le hk,
      fun S hw hqs a Δ => ⟨S.tsum_norm_multCoeff_mul_le_W hw hqs a Δ,
        S.tsum_norm_multCoeff_neg_mul_le_W hw hqs a Δ⟩, p4Edge_eqK14_paper hk⟩,
    fun {bt_lo} hlo => spinZ_eqK15_literal_a3 hk hlo,
    ⟨fun S {q} hq hs => S.P_sub_h_eq_K16 hq hs, fun S {q} hs => S.P_sub_h_eq_K17 hs,
      fun {bt a} hbt ha {N μ j} hN hN1 hμ {Φ} hΦ {b} hb => p4MultSlice_inversion hk hbt ha hN hN1 hμ hΦ hb⟩⟩
  · intro ζ hζ
    have hF := FStarHat_re_pos hζ
    refine ⟨hF, ?_, eaHat_re_pos hk hζ, norm_p4DataHat_w_lt_one hk hζ⟩
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]; linarith
  · intro bt hbt b hb
    have hζ := zetaB_re_pos hbt hb
    exact ⟨eaHat_re_pos hk hζ, norm_p4DataHat_w_lt_one hk hζ⟩

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.cap_L_asymp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.cap_L_asymp

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.K1_corner_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.K1_corner_bounds

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_K1_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_K1_paper

end FormalResearch.ModularBootstrap.Spin.SpinZ
