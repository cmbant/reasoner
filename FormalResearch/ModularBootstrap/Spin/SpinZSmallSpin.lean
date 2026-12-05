module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZK29
public import FormalResearch.ModularBootstrap.Spin.SpinZF3Mono
public import FormalResearch.ModularBootstrap.Spin.SpinZTipZero

/-!
# SPIN-Z Part L (L6): the small-spin inputs of the tip averaging (`spinnotes:L3a`)

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.3a (`spinnotes:L3a`),
the paragraph "For the small-spin specialization" after `eq:L-scaled-tip`; inputs
`spinnotes:K4a`(1) (`eq:K29`), `spinnotes:K4`(1) of `spinning_integer_exact_slope.tex`.

With `κ = κ_* - δ`, `0 ≤ δ ≤ 10⁻⁴`, `0 ≤ Δ ≤ 5·10⁻⁵`, `d = δ + Δ²`, `f_κ(Δ) = szF12 κ Δ`:

* `szF12_slope_ge_seven`/`szF12_sub_delta_le`: `∂_κ f_κ(Δ) = (2 - I) coth(π b_t)/b_t ≥ 7`
  (`isl:eq-F-I` for `I < 1/2`, `b_t ≤ ξ_* < 3/10`, `coth(π b_t) ≥ √2`), hence
  `f_κ(Δ) ≤ f_{κ_*}(Δ) - 7δ`;
* `szF12_small_spin`: `f_κ(Δ) ≤ d₀Δ - 58.8Δ² - 7δ` (`eq:K29` + the slope);
* `szF12_le_neg_two_d`: for `δ ≥ Δ` (plain slice), `f_κ(Δ) ≤ -2d` (needs `d₀ ≤ 5`);
* `smallSpin_sigma_ge_seven`: for `0 < Δ`, `δ ≤ Δ` (the `P_4` case) the effective tip coefficient
  `12 C₁^eff = f_κ(Δ) + (2/π)∫(Ẽ₀) + (2/π)∫ T/v²` built from the `k1_edge`/`k1_slit` majorants of
  `SpinZEnclosures` satisfies `12 C₁^eff ≤ -7d`.

The consumer is `tip_average_scaled_zetaB` (`Spin/SpinZTipAverageChart`): `hσ : cs * d ≤ σ` with
`σ = -12 C₁^eff` (`cs = 2` in the plain case, `cs = 7` in the `P_4` case).
-/

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Topology

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Elementary numerical facts -/

lemma arsinh_one_lt : Real.arsinh 1 < 94 / 100 := by
  change Real.log (1 + √(1 + 1 ^ 2)) < 94 / 100
  have hs2 : √(1 + 1 ^ 2 : ℝ) < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hexp : (1 + 3 / 2 : ℝ) < Real.exp (94 / 100) := by
    have h1 := Real.exp_one_gt_d9
    have h2 : Real.exp (94 / 100 : ℝ) = Real.exp 1 * Real.exp (-(6 / 100)) := by
      rw [← Real.exp_add]; norm_num
    have h3 : (94 / 100 : ℝ) ≤ Real.exp (-(6 / 100)) := by
      have := Real.add_one_le_exp (-(6 / 100) : ℝ); linarith
    rw [h2]
    nlinarith
  calc Real.log (1 + √(1 + 1 ^ 2)) < Real.log (Real.exp (94 / 100)) :=
        Real.log_lt_log (by positivity) (by linarith)
    _ = 94 / 100 := Real.log_exp _

lemma xiStar_lt_three_tenths : xiStar < 3 / 10 := by
  have hars := arsinh_one_lt
  unfold xiStar
  rw [div_lt_iff₀ Real.pi_pos]
  nlinarith [Real.pi_gt_d2]

lemma coth_one_le_two : Real.cosh 1 / Real.sinh 1 ≤ 2 := by
  have hs : 1 ≤ Real.sinh 1 := by
    have := Real.self_le_sinh_iff.mpr (zero_le_one : (0 : ℝ) ≤ 1); linarith
  have hc : Real.cosh 1 ≤ Real.sinh 1 + 1 := by
    have : Real.cosh 1 - Real.sinh 1 = Real.exp (-1) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    have h2 : Real.exp (-1) ≤ 1 := by
      rw [Real.exp_le_one_iff]; norm_num
    linarith
  rw [div_le_iff₀ (by linarith)]
  linarith

/-! ### The `κ`-derivative of `f_κ(Δ)` -/

/-- The slope `(2 - I) coth(π b_t) / b_t` with `I = ∫ Δ tanh(πx)/(π (x² + Δ)^{3/2}) ds`
(`isl:eq-F-I`, `spinnotes:L3a`). -/
noncomputable def szF12Kappa (κ Δ : ℝ) : ℝ :=
  (2 - ∫ s in Ioi (0 : ℝ), szDerivIntegrand (btOf κ Δ) Δ s) *
    (Real.cosh (π * btOf κ Δ) / Real.sinh (π * btOf κ Δ)) / btOf κ Δ

lemma hasDerivAt_btOf_kappa {κ Δ : ℝ} (h : 2 * Δ < κ) :
    HasDerivAt (fun k => btOf k Δ) (1 / (8 * btOf κ Δ)) κ := by
  have hpos : 0 < (κ - 2 * Δ) / 4 := by linarith
  have hb : btOf κ Δ = √((κ - 2 * Δ) / 4) := by
    unfold btOf; rw [max_eq_right (by linarith)]
  have hev : (fun k => btOf k Δ) =ᶠ[𝓝 κ] fun k => √((k - 2 * Δ) / 4) := by
    filter_upwards [Ioi_mem_nhds h] with k hk
    unfold btOf; rw [max_eq_right (by simp only [mem_Ioi] at hk; linarith)]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 : HasDerivAt (fun k : ℝ => (k - 2 * Δ) / 4) (1 / 4) κ := by
    simpa using ((hasDerivAt_id κ).sub_const (2 * Δ)).div_const 4
  have h2 := h1.sqrt hpos.ne'
  convert h2 using 1
  rw [hb]
  have : 0 < √((κ - 2 * Δ) / 4) := Real.sqrt_pos.2 hpos
  field_simp
  ring

lemma hasDerivAt_szF12_kappa {κ Δ : ℝ} (hΔ : 0 ≤ Δ) (h : 2 * Δ < κ) :
    HasDerivAt (fun k => szF12 k Δ) (szF12Kappa κ Δ) κ := by
  have hb : 0 < btOf κ Δ := by
    unfold btOf; exact Real.sqrt_pos.2 (by rw [max_eq_right (by linarith)]; linarith)
  have hbt := hasDerivAt_btOf_kappa h
  have hsinh : 0 < Real.sinh (π * btOf κ Δ) := Real.sinh_pos_iff.2 (by positivity)
  have hℓ : HasDerivAt (fun k => Real.log (Real.sinh (π * btOf k Δ)))
      (Real.cosh (π * btOf κ Δ) / Real.sinh (π * btOf κ Δ) * (π * (1 / (8 * btOf κ Δ)))) κ := by
    have h1 : HasDerivAt (fun k => π * btOf k Δ) (π * (1 / (8 * btOf κ Δ))) κ :=
      hbt.const_mul π
    have h2 := (h1.sinh).log hsinh.ne'
    convert h2 using 1
    field_simp
  have hev : (fun k => szF12 k Δ) =ᶠ[𝓝 κ]
      fun k => 12 * szC1Log (Real.log (Real.sinh (π * btOf k Δ))) Δ := by
    filter_upwards [Ioi_mem_nhds h] with k hk
    have hk' : 2 * Δ < k := hk
    have hbk : 0 < btOf k Δ := by
      unfold btOf; exact Real.sqrt_pos.2 (by rw [max_eq_right (by linarith)]; linarith)
    unfold szF12
    rw [szC1Log_log_sinh hbk]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  rcases hΔ.eq_or_lt with rfl | hΔp
  · -- `Δ = 0`: `f_κ(0) = (16/π) log sinh (π b_t)`
    have hev0 : (fun k => 12 * szC1Log (Real.log (Real.sinh (π * btOf k 0))) 0) =ᶠ[𝓝 κ]
        fun k => 12 * (4 / (3 * π)) * Real.log (Real.sinh (π * btOf k 0)) := by
      filter_upwards [Ioi_mem_nhds h] with k hk
      have hk' : 2 * 0 < k := by simpa using hk
      have hbk : 0 < btOf k 0 := by
        unfold btOf; exact Real.sqrt_pos.2 (by rw [max_eq_right (by linarith)]; linarith)
      rw [szC1Log_log_sinh hbk, szC1_zero hbk]; ring
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev0
    have := hℓ.const_mul (12 * (4 / (3 * π)))
    convert this using 1
    unfold szF12Kappa
    have hint : ∫ s in Ioi (0 : ℝ), szDerivIntegrand (btOf κ 0) 0 s = 0 := by
      simp [szDerivIntegrand]
    rw [hint]
    field_simp
    ring
  · have hd := hasDerivAt_szC1Log (Real.log (Real.sinh (π * btOf κ Δ))) hΔp
    rw [btOfLog_log_sinh hb] at hd
    have hc := (hd.scomp κ hℓ).const_mul 12
    refine hc.congr_deriv ?_
    unfold szF12Kappa
    have hsne := hsinh.ne'
    have hbne := hb.ne'
    have hpne := Real.pi_ne_zero
    simp only [smul_eq_mul]
    field_simp
    ring

/-! ### Slope bound `∂_κ f_κ(Δ) ≥ 7` -/

lemma btOf_facts {κ Δ : ℝ} (hκ1 : kappaStar - 1 / 10000 ≤ κ) (hκ2 : κ ≤ kappaStar)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 20000) :
    0 < btOf κ Δ ∧ btOf κ Δ ≤ xiStar ∧ 1 / 70 < btOf κ Δ ^ 2 ∧
      btOf κ Δ ^ 2 = (κ - 2 * Δ) / 4 := by
  have hk := one_sixteenth_lt_kappaStar
  have hpos : 0 ≤ κ - 2 * Δ := by linarith
  have hb : btOf κ Δ = √((κ - 2 * Δ) / 4) := by
    unfold btOf; rw [max_eq_right hpos]
  have hsq : btOf κ Δ ^ 2 = (κ - 2 * Δ) / 4 := by
    rw [hb, Real.sq_sqrt (by linarith)]
  refine ⟨?_, ?_, ?_, hsq⟩
  · rw [hb]; exact Real.sqrt_pos.2 (by linarith)
  · have : btOf κ Δ ^ 2 ≤ xiStar ^ 2 := by
      rw [hsq]; unfold kappaStar at hκ2; linarith
    exact abs_le_of_sq_le_sq' this xiStar_pos.le |>.2
  · rw [hsq]; linarith

theorem szF12_slope_ge_seven {κ Δ : ℝ} (hκ1 : kappaStar - 1 / 10000 ≤ κ) (hκ2 : κ ≤ kappaStar)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 20000) : 7 ≤ szF12Kappa κ Δ := by
  obtain ⟨hb, hbx, hb2, hsq⟩ := btOf_facts hκ1 hκ2 hΔ0 hΔ1
  set b := btOf κ Δ with hbdef
  -- `I < 1/2`
  have hratio : 98 / 100 ≤ b / √(b ^ 2 + Δ) := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 (by positivity))]
    have : √(b ^ 2 + Δ) ≤ b / (98 / 100) := by
      rw [Real.sqrt_le_left (by positivity)]
      rw [div_pow]
      rw [le_div_iff₀ (by norm_num)]
      nlinarith
    rw [le_div_iff₀ (by norm_num)] at this
    linarith
  have hI : ∫ s in Ioi (0 : ℝ), szDerivIntegrand b Δ s < 1 / 2 := by
    rcases hΔ0.eq_or_lt with rfl | hΔp
    · have : ∫ s in Ioi (0 : ℝ), szDerivIntegrand b 0 s = 0 := by simp [szDerivIntegrand]
      rw [this]; norm_num
    · have h1 := (szF_I_bound hb hΔp).1
      have h2 : 2 / (3 * Real.sqrt 3) ≤ 385 / 1000 := by
        rw [div_le_iff₀ (by positivity)]
        have : (1732 / 1000 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
        nlinarith
      have h3 : (Real.cosh 1 / Real.sinh 1) * (1 - b / √(b ^ 2 + Δ)) ≤ 2 * (2 / 100) := by
        have hn : 0 ≤ 1 - b / √(b ^ 2 + Δ) := by
          have : b / √(b ^ 2 + Δ) ≤ 1 := by
            rw [div_le_one (Real.sqrt_pos.2 (by positivity))]
            exact Real.le_sqrt_of_sq_le (by linarith)
          linarith
        have hc := coth_one_le_two
        have hc0 : 0 ≤ Real.cosh 1 / Real.sinh 1 :=
          div_nonneg (Real.cosh_pos _).le (Real.sinh_pos_iff.2 one_pos).le
        exact mul_le_mul hc (by linarith) hn (by norm_num)
      linarith
  -- `coth(π b) ≥ √2`
  have hcoth : √2 ≤ Real.cosh (π * b) / Real.sinh (π * b) := by
    have hsp : 0 < Real.sinh (π * b) := Real.sinh_pos_iff.2 (by positivity)
    have hs1 : Real.sinh (π * b) ≤ 1 := by
      rw [← sinh_pi_mul_xiStar]
      exact Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left hbx Real.pi_pos.le)
    rw [le_div_iff₀ hsp]
    have hc2 : (√2 * Real.sinh (π * b)) ^ 2 ≤ Real.cosh (π * b) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith [Real.cosh_sq (π * b), Real.sinh_sq (π * b)]
    exact abs_le_of_sq_le_sq' hc2 (Real.cosh_pos _).le |>.2
  have hxi := xiStar_lt_three_tenths
  have hs2 : (1414 / 1000 : ℝ) ≤ √2 := by
    exact Real.le_sqrt_of_sq_le (by norm_num)
  unfold szF12Kappa
  rw [← hbdef]
  rw [le_div_iff₀ hb]
  have hcoth' : (1414 / 1000 : ℝ) ≤ Real.cosh (π * b) / Real.sinh (π * b) := by linarith
  have h2I : 3 / 2 ≤ 2 - ∫ s in Ioi (0 : ℝ), szDerivIntegrand b Δ s := by linarith
  have := mul_le_mul h2I hcoth' (by norm_num) (by linarith)
  nlinarith

/-- `f_κ(Δ) ≤ f_{κ_*}(Δ) - 7 δ` for `κ = κ_* - δ`, `0 ≤ δ ≤ 10⁻⁴`, `0 ≤ Δ ≤ 5·10⁻⁵`. -/
theorem szF12_sub_delta_le {δ Δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 10000)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 20000) :
    szF12 (kappaStar - δ) Δ ≤ szF12 kappaStar Δ - 7 * δ := by
  have hk := one_sixteenth_lt_kappaStar
  have hD : Convex ℝ (Icc (kappaStar - δ) kappaStar) := convex_Icc _ _
  have hdiff : ∀ k ∈ Icc (kappaStar - δ) kappaStar,
      HasDerivAt (fun k => szF12 k Δ) (szF12Kappa k Δ) k := fun k hk' =>
    hasDerivAt_szF12_kappa hΔ0 (by linarith [hk'.1])
  have hmain := hD.mul_sub_le_image_sub_of_le_deriv (f := fun k => szF12 k Δ) (C := 7)
    (fun k hk' => (hdiff k hk').continuousAt.continuousWithinAt)
    (fun k hk' => (hdiff k (interior_subset hk')).differentiableAt.differentiableWithinAt)
    (fun k hk' => by
      rw [(hdiff k (interior_subset hk')).deriv]
      have hk'' := interior_subset hk'
      exact szF12_slope_ge_seven (by linarith [hk''.1]) hk''.2 hΔ0 hΔ1)
    (kappaStar - δ) (left_mem_Icc.2 (by linarith)) kappaStar (right_mem_Icc.2 (by linarith))
    (by linarith)
  linarith


/-! ### `d₀ ≤ 5` (`isl:eq-H26`: "indeed `d₀ < 5`") -/

lemma cosh_sub_one_le (x : ℝ) (hx : 0 ≤ x) : Real.cosh x - 1 ≤ x ^ 2 / 2 * Real.cosh x := by
  have hm : MonotoneOn (fun t : ℝ => t ^ 2 / 2 * Real.cosh t - Real.cosh t + 1) (Ici 0) := by
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ 2 / 2 * Real.cosh t - Real.cosh t + 1)
        (t * Real.cosh t + t ^ 2 / 2 * Real.sinh t - Real.sinh t) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2)
      have := ((h1.mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_cosh t)).add_const 1
      convert this using 1
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    have ht0 : 0 < t := ht
    have h1 : Real.sinh t ≤ t * Real.cosh t := by
      have := tanh_le_self ht0.le
      rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos t)] at this
      exact this
    have h2 : 0 ≤ t ^ 2 / 2 * Real.sinh t :=
      mul_nonneg (by positivity) (Real.sinh_nonneg_iff.2 ht0.le)
    linarith
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
  simp only [Real.cosh_zero] at this
  nlinarith

lemma arsinh_cosh_le (x : ℝ) (hx : 0 ≤ x) :
    Real.arsinh (Real.cosh x) ≤ 39 / 40 + 395 / 1000 * x ^ 2 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 39 / 40 + 395 / 1000 * t ^ 2 - Real.arsinh (Real.cosh t))
      (2 * (395 / 1000) * t - 1 / √(1 + Real.cosh t ^ 2) * Real.sinh t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => 39 / 40 + 395 / 1000 * t ^ 2) (2 * (395 / 1000) * t) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (395 / 1000)).const_add (39 / 40)
      convert this using 1; ring
    have h2 := (Real.hasDerivAt_arsinh (Real.cosh t)).comp t (Real.hasDerivAt_cosh t)
    exact h1.sub (h2.congr_deriv (by rw [one_div]))
  have hm : MonotoneOn (fun t : ℝ => 39 / 40 + 395 / 1000 * t ^ 2 - Real.arsinh (Real.cosh t)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    have ht0 : 0 < t := ht
    have hc1 : 1 ≤ Real.cosh t := Real.one_le_cosh t
    have hsq : Real.sinh t ^ 2 = Real.cosh t ^ 2 - 1 := by
      have := Real.cosh_sq_sub_sinh_sq t; linarith
    have hk := cosh_sub_one_le t ht0.le
    have hT : 0 < √(1 + Real.cosh t ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hTsq : √(1 + Real.cosh t ^ 2) ^ 2 = 1 + Real.cosh t ^ 2 := Real.sq_sqrt (by positivity)
    -- `sinh² ≤ (79/100)² t² (1 + cosh²)`
    have hmain : Real.sinh t ^ 2 ≤ (79 / 100 * t * √(1 + Real.cosh t ^ 2)) ^ 2 := by
      rw [mul_pow, hTsq, hsq]
      set c := Real.cosh t
      have hc0 : 0 < c := by linarith
      have h3 : (c ^ 2 - 1) ≤ t ^ 2 / 2 * c * (c + 1) := by nlinarith
      have h4 : t ^ 2 / 2 * c * (c + 1) ≤ (79 / 100) ^ 2 * t ^ 2 * (1 + c ^ 2) := by
        have : 0 ≤ t ^ 2 := sq_nonneg t
        have h5 : c * (c + 1) / 2 ≤ (79 / 100) ^ 2 * (1 + c ^ 2) := by nlinarith [sq_nonneg (c - 2)]
        nlinarith [mul_le_mul_of_nonneg_left h5 this]
      linarith
    have hle : Real.sinh t ≤ 79 / 100 * t * √(1 + Real.cosh t ^ 2) :=
      abs_le_of_sq_le_sq' hmain (by positivity) |>.2
    have : 1 / √(1 + Real.cosh t ^ 2) * Real.sinh t ≤ 2 * (395 / 1000) * t := by
      rw [one_div, inv_mul_le_iff₀ hT]
      linarith
    linarith
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
  simp only [Real.cosh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero] at this
  have h0 := arsinh_one_lt
  linarith

lemma rStar_le_of_nonneg {u : ℝ} (hu : 0 ≤ u) : rStar u ≤ 39 / 5 := by
  unfold rStar
  have hden : 0 < u ^ 2 + 1 / 4 := by positivity
  rw [div_le_iff₀ hden]
  have h := arsinh_cosh_le (π * u) (by positivity)
  have hpi : π ^ 2 < 98697 / 10000 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
  have : 395 / 1000 * (π * u) ^ 2 ≤ 39 / 10 * u ^ 2 := by
    rw [mul_pow]; nlinarith [sq_nonneg u]
  nlinarith

/-- `d₀ ≤ 5` (`isl:eq-H26`; the paper records `d₀ = 4.3552…`). -/
theorem szD0_le_five : szD0 ≤ 5 := by
  unfold szD0
  have hle : ∫ s in (0 : ℝ)..1, rStar (edgeU0 s) ≤ ∫ s in (0 : ℝ)..1, (39 / 5 : ℝ) := by
    refine intervalIntegral.integral_mono_on zero_le_one rStar_edgeU0_intervalIntegrable
      intervalIntegrable_const fun s hs => ?_
    exact rStar_le_of_nonneg (edgeU0_nonneg hs.1)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  have hπ : (312 / 100 : ℝ) ≤ π := by linarith [Real.pi_gt_d2]
  rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
  nlinarith

/-! ### Headlines -/

/-- **`f_κ(Δ) ≤ d₀Δ - 58.8Δ² - 7δ`** (`spinnotes:L3a`, small-spin specialization), `κ = κ_* - δ`,
`0 ≤ δ ≤ 10⁻⁴`, `0 ≤ Δ ≤ 5·10⁻⁵`: `eq:K29` (`spinnotes:K4a`(1), from the curvature bound
`hq` = field `k4a_quad` of `SpinZEnclosures`) plus the slope bound `∂_κ f_κ ≥ 7`. -/
theorem szF12_small_spin
    (hq : ∀ Δ ∈ Icc (0 : ℝ) (4 / 1000), iteratedDeriv 2 (szF12 kappaStar) Δ < -(1176 / 10))
    {δ Δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 10000) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 20000) :
    szF12 (kappaStar - δ) Δ ≤ szD0 * Δ - 588 / 10 * Δ ^ 2 - 7 * δ := by
  have h1 := szF12_sub_delta_le hδ0 hδ1 hΔ0 hΔ1
  have h2 := szF12_k29_of_curvature hq Δ ⟨hΔ0, by linarith⟩
  linarith

/-- **Plain slice, `δ ≥ Δ`: `f_κ(Δ) ≤ -2d`**, `d = δ + Δ²` (`spinnotes:L3a`). Uses `d₀ ≤ 5`
(`szD0_le_five`, the paper's "indeed `d₀ < 5`"; numerically `d₀ = 4.3552…`). -/
theorem szF12_le_neg_two_d
    (hq : ∀ Δ ∈ Icc (0 : ℝ) (4 / 1000), iteratedDeriv 2 (szF12 kappaStar) Δ < -(1176 / 10))
    {δ Δ : ℝ} (hδ1 : δ ≤ 1 / 10000) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 20000)
    (hΔδ : Δ ≤ δ) :
    szF12 (kappaStar - δ) Δ ≤ -2 * (δ + Δ ^ 2) := by
  have h := szF12_small_spin hq (hΔ0.trans hΔδ) hδ1 hΔ0 hΔ1
  nlinarith [mul_le_mul_of_nonneg_right szD0_le_five hΔ0, sq_nonneg Δ]

lemma rStar_edgeU0_integral_eq (Δ : ℝ) :
    2 / π * ∫ s in (0 : ℝ)..1, Δ * rStar (edgeU0 s) = Δ * szD0 := by
  rw [intervalIntegral.integral_const_mul]; unfold szD0; ring

/-- **`12 C₁^eff ≤ -7d` in the `P_4` case `0 < Δ`, `δ ≤ Δ`** (`spinnotes:L3a`, with
`spinnotes:K4`(1)): for `κ = κ_* - δ`, the clamped edge majorant `Em` and slit trial majorant `Tm`
of `SpinZEnclosures` (`k1_edge`, `k1_slit`) satisfy
`12 C₁^eff = f_κ(Δ) + (2/π)∫₀¹ Ẽ₀ ds + (2/π)∫₀¹ Tm/v² dv ≤ -7 (δ + Δ²)`,
with `Ẽ₀ = max 0 (edgeG …) - Δ r_*(u₀(s))` the clamped edge envelope (`-d₀Δ` boundary correction).
Only `k4a_quad`, `k1_edge`, `k1_slit` are used, and only through `D_s + D_e ≤ 51.8`
(the proof uses `D_s = 10.94`, `D_e = 3.73`; any `D_e ≤ 4.76` works equally). The conclusion also
returns the majorants with their integral bounds (`‖E‖₁`-type and `B_S`-type integrals). -/
theorem smallSpin_sigma_ge_seven (E : SpinZEnclosures) {δ Δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδΔ : δ ≤ Δ) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 20000) :
    ∃ Em Tm : ℝ → ℝ,
      IsEdgeMaj (p4Fam Δ) (kappaStar - δ) Δ Em ∧
      IsSlitMajTrial (p4Fam Δ) (kappaStar - δ) Δ Tm ∧
      IntervalIntegrable (fun s => max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s))
        volume 0 1 ∧
      IntervalIntegrable (fun v => Tm v / v ^ 2) volume 0 1 ∧
      2 / π * ∫ s in (0 : ℝ)..1,
          max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s) ≤ 373 / 100 * Δ ^ 2 ∧
      2 / π * ∫ v in (0 : ℝ)..1, Tm v / v ^ 2 ≤ 1094 / 100 * Δ ^ 2 ∧
      szF12 (kappaStar - δ) Δ +
          2 / π * (∫ s in (0 : ℝ)..1,
            (max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s) - Δ * rStar (edgeU0 s))) +
          2 / π * ∫ v in (0 : ℝ)..1, Tm v / v ^ 2 ≤ -7 * (δ + Δ ^ 2) := by
  have hδ1 : δ ≤ 1 / 10000 := by linarith
  have hκ : kappaStar - δ ∈ Icc (kappaStar - 1 / 10000) kappaStar :=
    ⟨by linarith, by linarith⟩
  obtain ⟨Em, hEm, hEi, hEb⟩ := E.k1_edge (kappaStar - δ) hκ Δ hΔ0 (by linarith) hΔ1
  obtain ⟨Tm, hTm, hTi, hTb⟩ := E.k1_slit (kappaStar - δ) hκ Δ hΔ0 (by linarith) hΔ1
  refine ⟨Em, Tm, hEm, hTm, hEi, hTi, hEb, hTb, ?_⟩
  have hf := szF12_small_spin E.k4a_quad hδ0 hδ1 hΔ0.le hΔ1
  have hint : ∫ s in (0 : ℝ)..1,
        (max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s) - Δ * rStar (edgeU0 s)) =
      (∫ s in (0 : ℝ)..1, max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s)) -
        ∫ s in (0 : ℝ)..1, Δ * rStar (edgeU0 s) :=
    intervalIntegral.integral_sub hEi (rStar_edgeU0_intervalIntegrable.const_mul Δ)
  have hr := rStar_edgeU0_integral_eq Δ
  have hπ : 0 < π := Real.pi_pos
  have : 2 / π * ∫ s in (0 : ℝ)..1,
        (max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s) - Δ * rStar (edgeU0 s)) =
      2 / π * (∫ s in (0 : ℝ)..1, max 0 (edgeG (p4Fam Δ) Em (fun s => Δ * rStar (edgeU0 s)) s)) -
        Δ * szD0 := by
    rw [hint, mul_sub, hr]
  rw [this]
  nlinarith [sq_nonneg Δ]

/-- **`Δ ≤ √d`** for `d = δ + Δ²`, `δ ≥ 0`: converts `K = O(Δ)`, `B_S = O(Δ²)` into the consumer's
`D₂ ≤ B √d` (`hD2B` of `tip_average_scaled_zetaB`). -/
theorem le_sqrt_delta_add_sq {δ Δ : ℝ} (hδ : 0 ≤ δ) : Δ ≤ √(δ + Δ ^ 2) :=
  Real.le_sqrt_of_sq_le (by linarith)

/-- Reduction of the consumer's `hD2B : D₂ ≤ B √d` to `D₂ ≤ C (B_S + K)`, `B_S ≤ c₁ Δ²`,
`K ≤ c₂ Δ` (`Δ ≤ 1`), as in the last lines of the proof of `eq:L-scaled-tip`. -/
theorem smallSpin_D2_le {δ Δ D2 C BS K c1 c2 : ℝ} (hδ : 0 ≤ δ) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hC : 0 ≤ C) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hD2 : D2 ≤ C * (BS + K))
    (hBS : BS ≤ c1 * Δ ^ 2) (hK : K ≤ c2 * Δ) : D2 ≤ C * (c1 + c2) * √(δ + Δ ^ 2) := by
  have h1 := le_sqrt_delta_add_sq (Δ := Δ) hδ
  have h2 : Δ ^ 2 ≤ Δ := by nlinarith
  calc D2 ≤ C * (BS + K) := hD2
    _ ≤ C * ((c1 + c2) * Δ) := by
        apply mul_le_mul_of_nonneg_left _ hC
        nlinarith [mul_le_mul_of_nonneg_left h2 hc1]
    _ ≤ C * (c1 + c2) * √(δ + Δ ^ 2) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.szF12_small_spin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms szF12_small_spin

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.szD0_le_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms szD0_le_five

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.szF12_le_neg_two_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms szF12_le_neg_two_d

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.smallSpin_sigma_ge_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smallSpin_sigma_ge_seven

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.smallSpin_D2_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smallSpin_D2_le

end FormalResearch.ModularBootstrap.Spin.SpinZ
