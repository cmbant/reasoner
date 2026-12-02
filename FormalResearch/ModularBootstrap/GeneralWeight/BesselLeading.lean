module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerEdgeAsymp
public import FormalResearch.ModularBootstrap.WeightAxioms.BesselGeneral

/-!
# Complex leading-order Bessel `I_n` asymptotics on the right half-plane (Step A4a)

Proves the complex right-half-plane bounds for `WeightAxioms.besselIC n w` (`n : ℕ`) needed for the
general-weight leading edge Hankel asymptotic (`ctu:strip` (2) at relative `O(c⁻¹)`):

* `besselIC_strip_decay`: `‖I_n(w)‖ ≤ (10 + n π) e^{Re w} ‖w‖^{-1/2}` for `0 ≤ Re w` and `16 ≤ ‖w‖`,
  uniformly in `Im w` (extending `besselI0C_strip_decay` to all integer orders `n : ℕ`).
* `hasDerivAt_besselIC_zero`: `I_0'(w) = I_1(w)`.
* `besselIC_recurrence`: `I_{n+2}(w) = I_n(w) - (2(n+1)/w) I_{n+1}(w)` for `w ≠ 0`.
* `besselOneTerm`: leading complex Bessel term `e^w / √(2π) * exp(-1/2 log w)`.
* `besselIC_leading_sharp`: for every `n : ℕ`, there exists `C > 0` such that for all `w : ℂ` with
  `2 ≤ w.re` and `18 ≤ ‖w‖`,
  `‖I_n(w) - besselOneTerm w‖ ≤ C * (e^{Re w} ‖w‖^{-3/2} + ‖w‖^{-1/2})`,
  proved from `besselI0C_two_term_sharp` (`n = 0`), Cauchy's derivative bound on `ball w (1/2)`
  (`n = 1`), and `besselIC_recurrence` (`n ≥ 2`).
-/

@[expose] public section

open Complex MeasureTheory intervalIntegral Set Metric Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.GeneralWeight

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.WeightAxioms

noncomputable section

/-! ### 1. Right-half-plane strip decay `‖I_n(w)‖ ≤ (10 + n π) e^{Re w} ‖w‖^{-1/2}` -/

private lemma sin_ge_two_div_pi_min_gw {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ π) :
    2 / π * min θ (π - θ) ≤ Real.sin θ := by
  rcases le_total θ (π / 2) with h | h
  · rw [min_eq_left (by linarith)]
    exact Real.mul_le_sin h0 h
  · rw [min_eq_right (by linarith), ← Real.sin_pi_sub]
    exact Real.mul_le_sin (by linarith) (by linarith)

private lemma sin_inv_sq_int_right {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ π / 2) :
    ∫ θ in (π / 2)..(π - δ), (Real.sin θ)⁻¹ ^ 2 ≤ π ^ 2 / 4 * δ⁻¹ := by
  have h1 : ∀ θ ∈ Icc (π / 2) (π - δ), (Real.sin θ)⁻¹ ^ 2 ≤ (π ^ 2 / 4) * (π - θ)⁻¹ ^ 2 := by
    intro θ hθ
    have h0 : 0 ≤ θ := by linarith [hθ.1, Real.pi_pos]
    have hpi : θ ≤ π := by linarith [hθ.2]
    have hmin : min θ (π - θ) = π - θ := min_eq_right (by linarith [hθ.1])
    have hsin : 2 / π * (π - θ) ≤ Real.sin θ := by
      simpa [hmin] using sin_ge_two_div_pi_min_gw h0 hpi
    have hpt : 0 < π - θ := by linarith [hθ.2]
    have h2pt : 0 < 2 / π * (π - θ) := by positivity
    have hinv : (Real.sin θ)⁻¹ ≤ (2 / π * (π - θ))⁻¹ := inv_anti₀ h2pt hsin
    have hsin_pos : 0 < Real.sin θ := lt_of_lt_of_le h2pt hsin
    have hsq : (Real.sin θ)⁻¹ ^ 2 ≤ (2 / π * (π - θ))⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hsin_pos.le) hinv 2
    refine hsq.trans_eq ?_
    field_simp [Real.pi_pos.ne']
    ring
  have hcont_l : ContinuousOn (fun θ : ℝ => (Real.sin θ)⁻¹ ^ 2) (uIcc (π / 2) (π - δ)) := by
    intro θ hθ
    rw [uIcc_of_le (by linarith)] at hθ
    have hsin : Real.sin θ ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1, Real.pi_pos]) (by linarith [hθ.2])).ne'
    exact (((Real.continuous_sin.continuousAt.inv₀ hsin).pow 2).continuousWithinAt)
  have hcont_inv : ContinuousOn (fun θ : ℝ => (π - θ)⁻¹ ^ 2) (uIcc (π / 2) (π - δ)) :=
    (ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id) fun θ hθ => by
      rw [uIcc_of_le (by linarith)] at hθ
      change π - θ ≠ 0
      linarith [hθ.2]).pow 2
  have hcont_r : ContinuousOn (fun θ : ℝ => (π ^ 2 / 4) * (π - θ)⁻¹ ^ 2)
      (uIcc (π / 2) (π - δ)) :=
    continuousOn_const.mul hcont_inv
  have hmono := intervalIntegral.integral_mono_on (by linarith)
    (hcont_l.intervalIntegrable (μ := volume)) (hcont_r.intervalIntegrable (μ := volume)) h1
  have hftc : ∫ θ in (π / 2)..(π - δ), (π - θ)⁻¹ ^ 2 = δ⁻¹ - (π / 2)⁻¹ := by
    have hd : ∀ θ ∈ uIcc (π / 2) (π - δ),
        HasDerivAt (fun t : ℝ => (π - t)⁻¹) ((π - θ)⁻¹ ^ 2) θ := by
      intro θ hθ
      rw [uIcc_of_le (by linarith)] at hθ
      have hne : π - θ ≠ 0 := by linarith [hθ.2]
      have hlin : HasDerivAt (fun t : ℝ => π - t) (-1) θ := (hasDerivAt_id θ).const_sub π
      convert hlin.inv hne using 1
      rw [inv_pow, neg_neg, one_div]
    have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_inv.intervalIntegrable
    simp only [sub_sub_cancel] at hres
    rw [show π - π / 2 = π / 2 by ring] at hres
    exact hres
  rw [intervalIntegral.integral_const_mul, hftc] at hmono
  refine hmono.trans ?_
  have hsub : δ⁻¹ - (π / 2)⁻¹ ≤ δ⁻¹ := sub_le_self _ (by positivity)
  nlinarith [sq_nonneg π]

/-- **Right-half-plane strip decay for `besselIC n`**: for every `n : ℕ`, `0 ≤ w.re`, and `16 ≤ ‖w‖`,
`‖I_n(w)‖ ≤ (10 + n π) e^{Re w} ‖w‖^{-1/2}`. -/
theorem besselIC_strip_decay (n : ℕ) {w : ℂ} (hw : 0 ≤ w.re) (hwn : 16 ≤ ‖w‖) :
    ‖besselIC n w‖ ≤ (10 + (n : ℝ) * π) * Real.exp w.re * ‖w‖ ^ (-(1 : ℝ) / 2) := by
  set δ : ℝ := ‖w‖ ^ (-(1 : ℝ) / 2) with hδdef
  have hw0 : 0 < ‖w‖ := by linarith
  have hwne : w ≠ 0 := norm_ne_zero_iff.mp hw0.ne'
  have hδpos : 0 < δ := Real.rpow_pos_of_pos hw0 _
  have hδ4 : δ ≤ 1 / 4 := by
    have h1 : (1 / 4 : ℝ) = (16 : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num),
        ← Real.sqrt_eq_rpow, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [hδdef, h1]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hwn (by norm_num)
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  have hδpi2 : δ < π / 2 := by linarith
  have hinv_w : ‖w‖⁻¹ = δ ^ 2 := by
    rw [hδdef, ← Real.rpow_natCast, ← Real.rpow_mul hw0.le]
    norm_num [Real.rpow_neg_one]
  have hwn_eq : ‖w‖ = δ⁻¹ ^ 2 := by
    rw [← inv_inv ‖w‖, hinv_w, inv_pow]
  let f : ℝ → ℂ := fun θ => Complex.exp (w * (Real.cos θ : ℝ)) * (Real.cos (n * θ) : ℝ)
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hsplit : ∫ θ in (0 : ℝ)..π, f θ =
      (∫ θ in (0 : ℝ)..δ, f θ) + (∫ θ in δ..(π - δ), f θ) + (∫ θ in (π - δ)..π, f θ) := by
    have h12 := (intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (hf_cont.intervalIntegrable 0 δ) (hf_cont.intervalIntegrable δ (π - δ))).symm
    have h123 := (intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (hf_cont.intervalIntegrable 0 (π - δ)) (hf_cont.intervalIntegrable (π - δ) π)).symm
    rw [← h12, ← h123]
  have hexp_pt : ∀ θ : ℝ, ‖Complex.exp (w * (Real.cos θ : ℝ))‖ ≤ Real.exp w.re := fun θ => by
    rw [Complex.norm_exp, mul_comm, Complex.re_ofReal_mul]
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_left hw (Real.cos_le_one θ))
  have hf_pt : ∀ θ : ℝ, ‖f θ‖ ≤ Real.exp w.re := fun θ => by
    dsimp [f]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖Complex.exp (w * (Real.cos θ : ℝ))‖ * |Real.cos (n * θ)|
        ≤ Real.exp w.re * 1 := mul_le_mul (hexp_pt θ) (Real.abs_cos_le_one _) (abs_nonneg _) (Real.exp_pos _).le
      _ = Real.exp w.re := mul_one _
  have hhead : ‖∫ θ in (0 : ℝ)..δ, f θ‖ ≤ δ * Real.exp w.re := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun θ _ => hf_pt θ)).trans_eq ?_
    rw [sub_zero, abs_of_pos hδpos]; ring
  have htail : ‖∫ θ in (π - δ)..π, f θ‖ ≤ δ * Real.exp w.re := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun θ _ => hf_pt θ)).trans_eq ?_
    rw [show π - (π - δ) = δ by ring, abs_of_pos hδpos]; ring
  have hsin_lb : ∀ θ ∈ uIcc δ (π - δ), 2 / π * δ ≤ Real.sin θ := by
    intro θ hθ
    rw [uIcc_of_le (by linarith)] at hθ
    have hmin : δ ≤ min θ (π - θ) := le_min hθ.1 (by linarith [hθ.2])
    calc 2 / π * δ ≤ 2 / π * min θ (π - θ) := by gcongr
      _ ≤ Real.sin θ := sin_ge_two_div_pi_min_gw (by linarith [hθ.1]) (by linarith [hθ.2])
  have hmid : ‖∫ θ in δ..(π - δ), f θ‖ ≤
      (2 * π + π ^ 2 / 2 + (n : ℝ) * π ^ 2 / 2) * δ * Real.exp w.re := by
    let F : ℝ → ℂ := fun θ =>
      Complex.exp (w * (Real.cos θ : ℝ)) * (Real.cos (n * θ) : ℝ) / (-w * (Real.sin θ : ℝ))
    let G : ℝ → ℂ := fun θ =>
      Complex.exp (w * (Real.cos θ : ℝ)) *
        (((n : ℝ) * Real.sin (n * θ) : ℝ) / (w * (Real.sin θ : ℝ)) +
          ((Real.cos (n * θ) * Real.cos θ : ℝ) : ℂ) / (w * (Real.sin θ : ℂ) ^ 2))
    have hF_deriv : ∀ θ ∈ uIcc δ (π - δ), HasDerivAt F (f θ + G θ) θ := by
      intro θ hθ
      rw [uIcc_of_le (by linarith)] at hθ
      have hsin_pos : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
      have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
      have hden_ne : (-w * (Real.sin θ : ℝ)) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hwne) hsinC
      have hu1 : HasDerivAt (fun t : ℝ => Complex.exp (w * (Real.cos t : ℝ)))
          (Complex.exp (w * (Real.cos θ : ℝ)) * (w * (-(Real.sin θ : ℝ)))) θ := by
        have hcos := (Real.hasDerivAt_cos θ).ofReal_comp
        simpa [mul_comm] using (hcos.const_mul w).cexp
      have hu2 : HasDerivAt (fun t : ℝ => (Real.cos (n * t) : ℂ))
          (-((n : ℝ) * Real.sin (n * θ) : ℝ) : ℂ) θ := by
        have h1 : HasDerivAt (fun t : ℝ => (n : ℝ) * t) (n : ℝ) θ := by
          simpa using (hasDerivAt_id θ).const_mul (n : ℝ)
        have h2 := ((Real.hasDerivAt_cos ((n : ℝ) * θ)).comp θ h1).ofReal_comp
        refine h2.congr_deriv ?_
        push_cast; ring
      have hv : HasDerivAt (fun t : ℝ => -w * (Real.sin t : ℝ)) (-w * (Real.cos θ : ℝ)) θ :=
        ((Real.hasDerivAt_sin θ).ofReal_comp).const_mul (-w)
      refine ((hu1.mul hu2).div hv hden_ne).congr_deriv ?_
      dsimp [f, G]
      field_simp [hwne, hsinC]
      push_cast
      ring
    have hG_cont : ContinuousOn G (uIcc δ (π - δ)) := by
      intro θ hθ
      rw [uIcc_of_le (by linarith)] at hθ
      have hsin_pos : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
      have hden1 : w * (Real.sin θ : ℂ) ≠ 0 :=
        mul_ne_zero hwne (Complex.ofReal_ne_zero.mpr hsin_pos.ne')
      have hden2 : w * (Real.sin θ : ℂ) ^ 2 ≠ 0 :=
        mul_ne_zero hwne (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hsin_pos.ne'))
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
    have hF_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      ((hf_cont.continuousOn.add hG_cont).intervalIntegrable)
    have hsplit_eq : ∫ θ in δ..(π - δ), f θ = (F (π - δ) - F δ) - ∫ θ in δ..(π - δ), G θ := by
      rw [intervalIntegral.integral_add (hf_cont.intervalIntegrable _ _) hG_cont.intervalIntegrable]
        at hF_eq
      exact eq_sub_of_add_eq hF_eq
    have hF_bd : ∀ θ ∈ uIcc δ (π - δ), ‖F θ‖ ≤ (π / 2) * δ * Real.exp w.re := by
      intro θ hθ
      have hsin := hsin_lb θ hθ
      have hsin_pos : 0 < Real.sin θ := lt_of_lt_of_le (by positivity) hsin
      have hF_eq_f : F θ = f θ / (-w * (Real.sin θ : ℝ)) := rfl
      have hden_n : ‖-w * (Real.sin θ : ℝ)‖ = ‖w‖ * Real.sin θ := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hsin_pos.le]
      rw [hF_eq_f, norm_div, hden_n]
      calc ‖f θ‖ / (‖w‖ * Real.sin θ)
          ≤ Real.exp w.re / (‖w‖ * (2 / π * δ)) := by gcongr; exact hf_pt θ
        _ = (π / 2) * δ * Real.exp w.re := by
            rw [hwn_eq]; field_simp [hδpos.ne', Real.pi_pos.ne']
    have hG_bd : ‖∫ θ in δ..(π - δ), G θ‖ ≤
        (π ^ 2 / 2 + (n : ℝ) * π ^ 2 / 2) * δ * Real.exp w.re := by
      have hsin_int : ∫ θ in δ..(π - δ), (Real.sin θ)⁻¹ ^ 2 ≤ π ^ 2 / 2 * δ⁻¹ := by
        have hcont_s : ContinuousOn (fun θ : ℝ => (Real.sin θ)⁻¹ ^ 2) (uIcc δ (π - δ)) := by
          intro θ hθ
          have hs := lt_of_lt_of_le (by positivity) (hsin_lb θ hθ)
          exact (((Real.continuous_sin.continuousAt.inv₀ hs.ne').pow 2).continuousWithinAt)
        have hsp : (∫ θ in δ..(π - δ), (Real.sin θ)⁻¹ ^ 2) =
            (∫ θ in δ..(π / 2), (Real.sin θ)⁻¹ ^ 2) +
            (∫ θ in (π / 2)..(π - δ), (Real.sin θ)⁻¹ ^ 2) :=
          (intervalIntegral.integral_add_adjacent_intervals
            ((hcont_s.mono (uIcc_subset_uIcc left_mem_uIcc
              (mem_uIcc.mpr (Or.inl ⟨hδpi2.le, by linarith⟩)))).intervalIntegrable)
            ((hcont_s.mono (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl ⟨hδpi2.le, by linarith⟩))
              right_mem_uIcc)).intervalIntegrable)).symm
        have hleft : ∫ θ in δ..(π / 2), (Real.sin θ)⁻¹ ^ 2 =
            ∫ θ in (π / 2)..(π - δ), (Real.sin θ)⁻¹ ^ 2 := by
          have hsub := intervalIntegral.integral_comp_sub_left (fun t : ℝ => (Real.sin t)⁻¹ ^ 2) π
            (a := π / 2) (b := π - δ)
          simp only [Real.sin_pi_sub] at hsub
          rw [show π - (π - δ) = δ by ring, show π - π / 2 = π / 2 by ring] at hsub
          exact hsub.symm
        rw [hsp, hleft]
        linarith [sin_inv_sq_int_right hδpos hδpi2.le]
      let B : ℝ → ℝ := fun θ =>
        Real.exp w.re * ((n : ℝ) * (π / 2) * δ + δ ^ 2 * (Real.sin θ)⁻¹ ^ 2)
      have hB_cont : ContinuousOn B (uIcc δ (π - δ)) := by
        intro θ hθ
        have hs := lt_of_lt_of_le (by positivity) (hsin_lb θ hθ)
        dsimp [B]
        exact (continuousAt_const.mul (continuousAt_const.add
          (continuousAt_const.mul ((Real.continuous_sin.continuousAt.inv₀ hs.ne').pow 2)))).continuousWithinAt
      have hG_le : ∀ θ ∈ Ioc δ (π - δ), ‖G θ‖ ≤ B θ := by
        intro θ hθ
        have hθ_u : θ ∈ uIcc δ (π - δ) := by rw [uIcc_of_le (by linarith)]; exact ⟨hθ.1.le, hθ.2⟩
        have hsin := hsin_lb θ hθ_u
        have hsin_pos : 0 < Real.sin θ := lt_of_lt_of_le (by positivity) hsin
        dsimp [G, B]
        rw [norm_mul]
        refine mul_le_mul (hexp_pt θ) ?_ (norm_nonneg _) (Real.exp_pos _).le
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_of_nonneg hsin_pos.le, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
          calc (n : ℝ) * |Real.sin (n * θ)| / (‖w‖ * Real.sin θ)
              ≤ (n : ℝ) * 1 / (‖w‖ * (2 / π * δ)) := by
                gcongr
                exact Real.abs_sin_le_one _
            _ = (n : ℝ) * (π / 2) * δ := by
                rw [hwn_eq]; field_simp [hδpos.ne', Real.pi_pos.ne']
        · rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_of_nonneg hsin_pos.le, abs_mul]
          calc |Real.cos (n * θ)| * |Real.cos θ| / (‖w‖ * Real.sin θ ^ 2)
              ≤ (1 * 1) / (‖w‖ * Real.sin θ ^ 2) := by
                gcongr
                · exact Real.abs_cos_le_one _
                · exact Real.abs_cos_le_one _
            _ = δ ^ 2 * (Real.sin θ)⁻¹ ^ 2 := by
                rw [hwn_eq, inv_pow]; field_simp [hδpos.ne', hsin_pos.ne']
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le (by linarith)
        (Eventually.of_forall hG_le) (hB_cont.intervalIntegrable (μ := volume))
      have hB_int : ∫ θ in δ..(π - δ), B θ ≤
          (π ^ 2 / 2 + (n : ℝ) * π ^ 2 / 2) * δ * Real.exp w.re := by
        dsimp [B]
        rw [intervalIntegral.integral_const_mul]
        have hcont_s : ContinuousOn (fun θ : ℝ => δ ^ 2 * (Real.sin θ)⁻¹ ^ 2) (uIcc δ (π - δ)) := by
          intro θ hθ
          have hs := lt_of_lt_of_le (by positivity) (hsin_lb θ hθ)
          exact (continuousAt_const.mul ((Real.continuous_sin.continuousAt.inv₀ hs.ne').pow 2)).continuousWithinAt
        rw [intervalIntegral.integral_add (intervalIntegrable_const (μ := volume)) hcont_s.intervalIntegrable,
          intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
        have hlen : π - δ - δ ≤ π := by linarith
        have ht1 : (π - δ - δ) * ((n : ℝ) * (π / 2) * δ) ≤ (n : ℝ) * π ^ 2 / 2 * δ := by
          have : 0 ≤ (n : ℝ) * (π / 2) * δ := by positivity
          calc (π - δ - δ) * ((n : ℝ) * (π / 2) * δ)
              ≤ π * ((n : ℝ) * (π / 2) * δ) := mul_le_mul_of_nonneg_right hlen this
            _ = (n : ℝ) * π ^ 2 / 2 * δ := by ring
        have ht2 : δ ^ 2 * ∫ θ in δ..(π - δ), (Real.sin θ)⁻¹ ^ 2 ≤ π ^ 2 / 2 * δ := by
          calc δ ^ 2 * ∫ θ in δ..(π - δ), (Real.sin θ)⁻¹ ^ 2
              ≤ δ ^ 2 * (π ^ 2 / 2 * δ⁻¹) := mul_le_mul_of_nonneg_left hsin_int (sq_nonneg δ)
            _ = π ^ 2 / 2 * δ := by field_simp [hδpos.ne']
        nlinarith [Real.exp_pos w.re]
      exact hnorm.trans hB_int
    rw [hsplit_eq]
    calc ‖(F (π - δ) - F δ) - ∫ θ in δ..(π - δ), G θ‖
        ≤ (‖F (π - δ)‖ + ‖F δ‖) + ‖∫ θ in δ..(π - δ), G θ‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ ((π / 2) * δ * Real.exp w.re + (π / 2) * δ * Real.exp w.re) +
            (π ^ 2 / 2 + (n : ℝ) * π ^ 2 / 2) * δ * Real.exp w.re := by
          gcongr
          · exact hF_bd (π - δ) right_mem_uIcc
          · exact hF_bd δ left_mem_uIcc
      _ ≤ (2 * π + π ^ 2 / 2 + (n : ℝ) * π ^ 2 / 2) * δ * Real.exp w.re := by
          have hde : 0 ≤ δ * Real.exp w.re := by positivity
          nlinarith [Real.pi_pos, hde]
  rw [besselIC_eq_integral, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    hsplit]
  have hsum : ‖(∫ θ in (0 : ℝ)..δ, f θ) + (∫ θ in δ..(π - δ), f θ) + (∫ θ in (π - δ)..π, f θ)‖ ≤
      (2 + 2 * π + π ^ 2 / 2 + (n : ℝ) * π ^ 2 / 2) * δ * Real.exp w.re := by
    calc _ ≤ ‖∫ θ in (0 : ℝ)..δ, f θ‖ + ‖∫ θ in δ..(π - δ), f θ‖ + ‖∫ θ in (π - δ)..π, f θ‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ δ * Real.exp w.re + (2 * π + π ^ 2 / 2 + (n : ℝ) * π ^ 2 / 2) * δ * Real.exp w.re +
            δ * Real.exp w.re := add_le_add (add_le_add hhead hmid) htail
      _ = (2 + 2 * π + π ^ 2 / 2 + (n : ℝ) * π ^ 2 / 2) * δ * Real.exp w.re := by ring
  have hconst : π⁻¹ * (2 + 2 * π + π ^ 2 / 2 + (n : ℝ) * π ^ 2 / 2) ≤ 10 + (n : ℝ) * π := by
    rw [inv_mul_le_iff₀ Real.pi_pos]
    have hpi4 := Real.pi_lt_four
    nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n]
  calc π⁻¹ * ‖(∫ θ in (0 : ℝ)..δ, f θ) + (∫ θ in δ..(π - δ), f θ) + (∫ θ in (π - δ)..π, f θ)‖
      ≤ π⁻¹ * ((2 + 2 * π + π ^ 2 / 2 + (n : ℝ) * π ^ 2 / 2) * δ * Real.exp w.re) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr Real.pi_pos.le)
    _ = (π⁻¹ * (2 + 2 * π + π ^ 2 / 2 + (n : ℝ) * π ^ 2 / 2)) * Real.exp w.re * δ := by ring
    _ ≤ (10 + (n : ℝ) * π) * Real.exp w.re * δ := by gcongr

/-! ### 2. `I_0' = I_1` and Bessel recurrence `I_{n+2}(w) = I_n(w) - (2(n+1)/w) I_{n+1}(w)` -/

lemma besselIC_zero_eq_integration (w : ℂ) : besselIC 0 w = Integration.besselI0C w := by
  rw [besselIC_eq_integral]
  unfold Integration.besselI0C
  simp

/-- Derivative of `I_0`: `I_0'(w) = I_1(w)` for all `w : ℂ`. -/
theorem hasDerivAt_besselIC_zero (w : ℂ) : HasDerivAt (besselIC 0) (besselIC 1 w) w := by
  have heq : besselIC 0 = fun z : ℂ =>
      (π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..π, Complex.exp (z * (Real.cos θ : ℝ)) := by
    ext z; rw [besselIC_eq_integral]; simp
  rw [heq, besselIC_eq_integral]
  simp only [Nat.cast_one, one_mul]
  let F : ℂ → ℝ → ℂ := fun z θ => Complex.exp (z * (Real.cos θ : ℝ))
  let F' : ℂ → ℝ → ℂ := fun z θ => Complex.exp (z * (Real.cos θ : ℝ)) * (Real.cos θ : ℝ)
  have hF_meas : ∀ᶠ z in 𝓝 w, AEStronglyMeasurable (F z) (volume.restrict (uIoc 0 π)) :=
    Eventually.of_forall fun z => (by dsimp [F]; fun_prop : Continuous (F z)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F w) volume 0 π :=
    (by dsimp [F]; fun_prop : Continuous (F w)).intervalIntegrable 0 π
  have hF'_meas : AEStronglyMeasurable (F' w) (volume.restrict (uIoc 0 π)) :=
    (by dsimp [F']; fun_prop : Continuous (F' w)).aestronglyMeasurable
  have hbound : ∀ᵐ θ ∂volume, θ ∈ uIoc 0 π →
      ∀ z ∈ ball w 1, ‖F' z θ‖ ≤ Real.exp (‖w‖ + 1) := by
    refine Eventually.of_forall fun θ _ z hz => ?_
    dsimp [F']
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have hz_norm : ‖z‖ ≤ ‖w‖ + 1 := by
      have h1 : ‖z - w‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      calc ‖z‖ = ‖(z - w) + w‖ := by ring_nf
        _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
        _ ≤ ‖w‖ + 1 := by linarith
    have hre : (z * (Real.cos θ : ℝ)).re ≤ ‖w‖ + 1 := by
      calc (z * (Real.cos θ : ℝ)).re ≤ ‖z * (Real.cos θ : ℝ)‖ := Complex.re_le_norm _
        _ = ‖z‖ * |Real.cos θ| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (‖w‖ + 1) * 1 := mul_le_mul hz_norm (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ = ‖w‖ + 1 := mul_one _
    calc Real.exp (z * (Real.cos θ : ℝ)).re * |Real.cos θ|
        ≤ Real.exp (‖w‖ + 1) * 1 :=
          mul_le_mul (Real.exp_le_exp.mpr hre) (Real.abs_cos_le_one _) (abs_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (‖w‖ + 1) := mul_one _
  have hdiff : ∀ᵐ θ ∂volume, θ ∈ uIoc 0 π →
      ∀ z ∈ ball w 1, HasDerivAt (fun u => F u θ) (F' z θ) z := by
    refine Eventually.of_forall fun θ _ z _ => ?_
    have hd : HasDerivAt (fun u : ℂ => u * (Real.cos θ : ℂ)) (Real.cos θ : ℂ) z := by
      simpa using (hasDerivAt_id z).mul_const (Real.cos θ : ℂ)
    exact hd.cexp
  have key := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds w one_pos) hF_meas hF_int hF'_meas hbound
    intervalIntegrable_const hdiff).2
  exact key.const_mul (π : ℂ)⁻¹

/-- **Bessel recurrence (`I_{n+2}(w) = I_n(w) - (2(n+1)/w) I_{n+1}(w)`)** for all `n : ℕ` and `w ≠ 0`. -/
theorem besselIC_recurrence (n : ℕ) {w : ℂ} (hw : w ≠ 0) :
    besselIC (n + 2) w = besselIC n w - (2 * ((n : ℂ) + 1) / w) * besselIC (n + 1) w := by
  rw [besselIC_eq_integral (n + 2), besselIC_eq_integral n, besselIC_eq_integral (n + 1)]
  have htrig : ∀ θ : ℝ, Real.cos ((n : ℝ) * θ) - Real.cos (((n + 2 : ℕ) : ℝ) * θ) =
      2 * Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.sin θ := fun θ => by
    have h1 : Real.cos ((n : ℝ) * θ) =
        Real.cos (((n + 1 : ℕ) : ℝ) * θ) * Real.cos θ +
          Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
      rw [← Real.cos_sub]; congr 1; push_cast; ring
    have h2 : Real.cos (((n + 2 : ℕ) : ℝ) * θ) =
        Real.cos (((n + 1 : ℕ) : ℝ) * θ) * Real.cos θ -
          Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
      rw [← Real.cos_add]; congr 1; push_cast; ring
    linarith
  let F : ℝ → ℂ := fun θ =>
    Complex.exp (w * (Real.cos θ : ℝ)) * (Real.sin (((n + 1 : ℕ) : ℝ) * θ) : ℝ)
  have hF_deriv : ∀ θ ∈ uIcc (0 : ℝ) π,
      HasDerivAt F
        (Complex.exp (w * (Real.cos θ : ℝ)) *
          (-w * (Real.sin θ : ℝ) * (Real.sin (((n + 1 : ℕ) : ℝ) * θ) : ℝ) +
            ((n : ℂ) + 1) * (Real.cos (((n + 1 : ℕ) : ℝ) * θ) : ℝ))) θ := by
    intro θ _
    have hu1 : HasDerivAt (fun t : ℝ => Complex.exp (w * (Real.cos t : ℝ)))
        (Complex.exp (w * (Real.cos θ : ℝ)) * (w * (-(Real.sin θ : ℝ)))) θ := by
      have hcos := (Real.hasDerivAt_cos θ).ofReal_comp
      simpa [mul_comm] using (hcos.const_mul w).cexp
    have hu2 : HasDerivAt (fun t : ℝ => (Real.sin (((n + 1 : ℕ) : ℝ) * t) : ℂ))
        (((n : ℂ) + 1) * (Real.cos (((n + 1 : ℕ) : ℝ) * θ) : ℝ)) θ := by
      have h1 : HasDerivAt (fun t : ℝ => ((n + 1 : ℕ) : ℝ) * t) ((n + 1 : ℕ) : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul ((n + 1 : ℕ) : ℝ)
      have h2 := ((Real.hasDerivAt_sin (((n + 1 : ℕ) : ℝ) * θ)).comp θ h1).ofReal_comp
      refine h2.congr_deriv ?_
      push_cast; ring
    refine (hu1.mul hu2).congr_deriv ?_
    ring
  have hF0 : F 0 = 0 := by simp [F]
  have hFpi : F π = 0 := by
    dsimp [F]
    rw [show ((n + 1 : ℕ) : ℝ) * π = ((n + 1 : ℕ) : ℝ) * π from rfl,
      Real.sin_nat_mul_pi, Complex.ofReal_zero, mul_zero]
  have hcont_d : Continuous (fun θ : ℝ =>
      Complex.exp (w * (Real.cos θ : ℝ)) *
        (-w * (Real.sin θ : ℝ) * (Real.sin (((n + 1 : ℕ) : ℝ) * θ) : ℝ) +
          ((n : ℂ) + 1) * (Real.cos (((n + 1 : ℕ) : ℝ) * θ) : ℝ))) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont_d.intervalIntegrable 0 π)
  rw [hFpi, hF0, sub_zero] at hftc
  have hsplit : ∫ θ in (0 : ℝ)..π,
        Complex.exp (w * (Real.cos θ : ℝ)) *
          (-w * (Real.sin θ : ℝ) * (Real.sin (((n + 1 : ℕ) : ℝ) * θ) : ℝ) +
            ((n : ℂ) + 1) * (Real.cos (((n + 1 : ℕ) : ℝ) * θ) : ℝ)) =
      (-w / 2) * (∫ θ in (0 : ℝ)..π,
          Complex.exp (w * (Real.cos θ : ℝ)) *
            ((Real.cos ((n : ℝ) * θ) : ℂ) - (Real.cos (((n + 2 : ℕ) : ℝ) * θ) : ℂ))) +
        ((n : ℂ) + 1) * (∫ θ in (0 : ℝ)..π,
          Complex.exp (w * (Real.cos θ : ℝ)) * (Real.cos (((n + 1 : ℕ) : ℝ) * θ) : ℝ)) := by
    have h1 : Continuous (fun θ : ℝ =>
        (-w / 2) * (Complex.exp (w * (Real.cos θ : ℝ)) *
          ((Real.cos ((n : ℝ) * θ) : ℂ) - (Real.cos (((n + 2 : ℕ) : ℝ) * θ) : ℂ)))) := by fun_prop
    have h2 : Continuous (fun θ : ℝ =>
        ((n : ℂ) + 1) * (Complex.exp (w * (Real.cos θ : ℝ)) *
          (Real.cos (((n + 1 : ℕ) : ℝ) * θ) : ℝ))) := by fun_prop
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (h1.intervalIntegrable 0 π) (h2.intervalIntegrable 0 π)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have ht : (Real.cos ((n : ℝ) * θ) : ℂ) - (Real.cos (((n + 2 : ℕ) : ℝ) * θ) : ℂ) =
        2 * (Real.sin (((n + 1 : ℕ) : ℝ) * θ) : ℂ) * (Real.sin θ : ℂ) := by
      exact_mod_cast htrig θ
    rw [ht]; ring
  rw [hsplit] at hftc
  have hsub_int : ∫ θ in (0 : ℝ)..π,
        Complex.exp (w * (Real.cos θ : ℝ)) *
          ((Real.cos ((n : ℝ) * θ) : ℂ) - (Real.cos (((n + 2 : ℕ) : ℝ) * θ) : ℂ)) =
      (∫ θ in (0 : ℝ)..π, Complex.exp (w * (Real.cos θ : ℝ)) * (Real.cos ((n : ℝ) * θ) : ℝ)) -
      (∫ θ in (0 : ℝ)..π,
        Complex.exp (w * (Real.cos θ : ℝ)) * (Real.cos (((n + 2 : ℕ) : ℝ) * θ) : ℝ)) := by
    have hc1 : Continuous (fun θ : ℝ =>
        Complex.exp (w * (Real.cos θ : ℝ)) * (Real.cos ((n : ℝ) * θ) : ℝ)) := by fun_prop
    have hc2 : Continuous (fun θ : ℝ =>
        Complex.exp (w * (Real.cos θ : ℝ)) * (Real.cos (((n + 2 : ℕ) : ℝ) * θ) : ℝ)) := by fun_prop
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 π) (hc2.intervalIntegrable 0 π)]
    refine intervalIntegral.integral_congr fun θ _ => by ring
  rw [hsub_int] at hftc
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp [hw, hpi] at hftc ⊢
  linear_combination hftc

/-! ### 3. Leading asymptotic `besselOneTerm` and `besselIC_leading_sharp` for all `n : ℕ` -/

/-- Leading complex Bessel asymptotic `e^w / √(2π) * exp(-(1/2) log w)` on `Re w > 0`. -/
def besselOneTerm (w : ℂ) : ℂ :=
  (Complex.exp w / ((√(2 * π) : ℝ) : ℂ)) * Complex.exp (-(1 / 2 : ℂ) * Complex.log w)

lemma norm_besselOneTerm {w : ℂ} (hw : w ≠ 0) :
    ‖besselOneTerm w‖ = Real.exp w.re / (√(2 * π) * ‖w‖ ^ (1 / 2 : ℝ)) := by
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  unfold besselOneTerm
  rw [norm_mul, norm_div, Complex.norm_exp, Complex.norm_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hre : (-(1 / 2 : ℂ) * Complex.log w).re = -(1 / 2 : ℝ) * Real.log ‖w‖ := by
    rw [Complex.mul_re, Complex.log_re]
    norm_num
  rw [hre, show -(1 / 2 : ℝ) * Real.log ‖w‖ = Real.log ‖w‖ * (-(1 / 2 : ℝ)) by ring,
    ← Real.rpow_def_of_pos hnorm_pos, Real.rpow_neg hnorm_pos.le]
  ring

lemma hasDerivAt_besselOneTerm {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt besselOneTerm (besselOneTerm w * (1 - 1 / (2 * w))) w := by
  have hslit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw)
  have hwne : w ≠ 0 := Complex.slitPlane_ne_zero hslit
  have h1 : HasDerivAt (fun z : ℂ => Complex.exp z / ((√(2 * π) : ℝ) : ℂ))
      (Complex.exp w / ((√(2 * π) : ℝ) : ℂ)) w :=
    (Complex.hasDerivAt_exp w).div_const _
  have h2 : HasDerivAt (fun z : ℂ => Complex.exp (-(1 / 2 : ℂ) * Complex.log z))
      (Complex.exp (-(1 / 2 : ℂ) * Complex.log w) * (-(1 / 2 : ℂ) * w⁻¹)) w := by
    have hlog := (Complex.hasDerivAt_log hslit).const_mul (-(1 / 2 : ℂ))
    simpa [mul_comm] using hlog.cexp
  refine (h1.mul h2).congr_deriv ?_
  unfold besselOneTerm
  field_simp [hwne]
  ring

private lemma besselIC_zero_leading_sharp {w : ℂ} (hw : 1 ≤ w.re) (hwn : 16 ≤ ‖w‖) :
    ‖besselIC 0 w - besselOneTerm w‖ ≤
      10 * Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2) + 10 * ‖w‖ ^ (-(1 : ℝ) / 2) := by
  rw [besselIC_zero_eq_integration]
  have hw0 : 0 < ‖w‖ := by linarith
  have hwne : w ≠ 0 := norm_ne_zero_iff.mp hw0.ne'
  have h2t := besselI0C_two_term_sharp hw hwn
  have hdiff : besselTwoTerm w - besselOneTerm w = besselOneTerm w / (8 * w) := by
    unfold besselTwoTerm besselOneTerm
    field_simp [hwne]
    ring
  have hterm : ‖besselTwoTerm w - besselOneTerm w‖ ≤
      (1 / 8) * Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2) := by
    rw [hdiff, norm_div, norm_mul, Complex.norm_ofNat, norm_besselOneTerm hwne]
    have hpi : 1 ≤ √(2 * π) := by
      rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
    have hrpow : (‖w‖ ^ (1 / 2 : ℝ) * ‖w‖)⁻¹ = ‖w‖ ^ (-(3 : ℝ) / 2) := by
      calc (‖w‖ ^ (1 / 2 : ℝ) * ‖w‖)⁻¹
          = (‖w‖ ^ (1 / 2 : ℝ) * ‖w‖ ^ (1 : ℝ))⁻¹ := by rw [Real.rpow_one]
        _ = (‖w‖ ^ (3 / 2 : ℝ))⁻¹ := by rw [← Real.rpow_add hw0]; norm_num
        _ = ‖w‖ ^ (-(3 : ℝ) / 2) := by rw [← Real.rpow_neg hw0.le]; congr 1; norm_num
    calc Real.exp w.re / (√(2 * π) * ‖w‖ ^ (1 / 2 : ℝ)) / (8 * ‖w‖)
        = (1 / (8 * √(2 * π))) * Real.exp w.re * (‖w‖ ^ (1 / 2 : ℝ) * ‖w‖)⁻¹ := by
          field_simp [hw0.ne', (Real.rpow_pos_of_pos hw0 _).ne']
      _ = (1 / (8 * √(2 * π))) * Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2) := by rw [hrpow]
      _ ≤ (1 / 8) * Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2) := by
          gcongr
          linarith
  have h70 : 70 * Real.exp w.re * ‖w‖ ^ (-(5 : ℝ) / 2) ≤
      (70 / 16) * Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2) := by
    have hr : ‖w‖ ^ (-(5 : ℝ) / 2) = ‖w‖ ^ (-(3 : ℝ) / 2) * ‖w‖⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hw0]; congr 1; norm_num
    rw [hr]
    have hinv : ‖w‖⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hwn
    calc 70 * Real.exp w.re * (‖w‖ ^ (-(3 : ℝ) / 2) * ‖w‖⁻¹)
        ≤ 70 * Real.exp w.re * (‖w‖ ^ (-(3 : ℝ) / 2) * 16⁻¹) := by gcongr
      _ = (70 / 16) * Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2) := by ring
  calc ‖Integration.besselI0C w - besselOneTerm w‖
      = ‖(Integration.besselI0C w - besselTwoTerm w) + (besselTwoTerm w - besselOneTerm w)‖ := by
        ring_nf
    _ ≤ ‖Integration.besselI0C w - besselTwoTerm w‖ + ‖besselTwoTerm w - besselOneTerm w‖ :=
        norm_add_le _ _
    _ ≤ (70 * Real.exp w.re * ‖w‖ ^ (-(5 : ℝ) / 2) + 10 * ‖w‖ ^ (-(1 : ℝ) / 2)) +
          (1 / 8) * Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2) := add_le_add h2t hterm
    _ ≤ (70 / 16) * Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2) + 10 * ‖w‖ ^ (-(1 : ℝ) / 2) +
          (1 / 8) * Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2) := by linarith
    _ ≤ 10 * Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2) + 10 * ‖w‖ ^ (-(1 : ℝ) / 2) := by
        have : 0 ≤ Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2) := by positivity
        nlinarith

private lemma besselIC_one_leading_sharp {w : ℂ} (hw : 2 ≤ w.re) (hwn : 18 ≤ ‖w‖) :
    ‖besselIC 1 w - besselOneTerm w‖ ≤
      130 * (Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2) + ‖w‖ ^ (-(1 : ℝ) / 2)) := by
  have hw0 : 0 < ‖w‖ := by linarith
  have hwne : w ≠ 0 := norm_ne_zero_iff.mp hw0.ne'
  let E : ℂ → ℂ := fun z => besselIC 0 z - besselOneTerm z
  have hE_diff : DiffContOnCl ℂ E (ball w (1 / 2)) := by
    have hdiff_on : DifferentiableOn ℂ E (ball w 1) := fun z hz => by
      have hz_re : 1 < z.re := by
        have h1 : ‖z - w‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have h2 : |(z - w).re| < 1 := (Complex.abs_re_le_norm _).trans_lt h1
        have h3 : (z - w).re = z.re - w.re := by simp
        linarith [(abs_lt.mp (h3 ▸ h2)).1]
      exact (((besselIC_entire 0 z).sub (hasDerivAt_besselOneTerm (by linarith)).differentiableAt)).differentiableWithinAt
    exact (hdiff_on.mono (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1)))).diffContOnCl
  have hE_sphere : ∀ z ∈ sphere w (1 / 2),
      ‖E z‖ ≤ 60 * (Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2) + ‖w‖ ^ (-(1 : ℝ) / 2)) := by
    intro z hz
    have hzw : ‖z - w‖ = 1 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hz_re_lo : 1 ≤ z.re := by
      have h1 : |(z - w).re| ≤ 1 / 2 := (Complex.abs_re_le_norm _).trans hzw.le
      have h2 : (z - w).re = z.re - w.re := by simp
      linarith [(abs_le.mp (h2 ▸ h1)).1]
    have hz_re_hi : z.re ≤ w.re + 1 / 2 := by
      have h1 : |(z - w).re| ≤ 1 / 2 := (Complex.abs_re_le_norm _).trans hzw.le
      have h2 : (z - w).re = z.re - w.re := by simp
      linarith [(abs_le.mp (h2 ▸ h1)).2]
    have hz_norm_lo : (1 / 2) * ‖w‖ ≤ ‖z‖ := by
      have h1 := norm_sub_norm_le w z
      rw [norm_sub_rev, hzw] at h1
      linarith
    have hz_16 : 16 ≤ ‖z‖ := by
      have h1 := norm_sub_norm_le w z
      rw [norm_sub_rev, hzw] at h1
      linarith
    have h0 := besselIC_zero_leading_sharp hz_re_lo hz_16
    have hexp_le : Real.exp z.re ≤ 2 * Real.exp w.re := by
      calc Real.exp z.re ≤ Real.exp (w.re + 1 / 2) := Real.exp_le_exp.mpr hz_re_hi
        _ = Real.exp w.re * Real.exp (1 / 2) := Real.exp_add _ _
        _ ≤ Real.exp w.re * 2 := by
            gcongr
            have h1 := Real.exp_one_lt_d9
            have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
              rw [sq, ← Real.exp_add]; norm_num
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        _ = 2 * Real.exp w.re := by ring
    have hr32 : ‖z‖ ^ (-(3 : ℝ) / 2) ≤ 3 * ‖w‖ ^ (-(3 : ℝ) / 2) := by
      have h1 : ‖z‖ ^ (-(3 : ℝ) / 2) ≤ ((1 / 2) * ‖w‖) ^ (-(3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hz_norm_lo (by norm_num)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hw0.le] at h1
      have h2 : (1 / 2 : ℝ) ^ (-(3 : ℝ) / 2) ≤ 3 := by
        rw [show (-(3 : ℝ) / 2) = -(3 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num),
          one_div, Real.inv_rpow (by norm_num), inv_inv]
        have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hw0.le _))
    have hr12 : ‖z‖ ^ (-(1 : ℝ) / 2) ≤ 2 * ‖w‖ ^ (-(1 : ℝ) / 2) := by
      have h1 : ‖z‖ ^ (-(1 : ℝ) / 2) ≤ ((1 / 2) * ‖w‖) ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hz_norm_lo (by norm_num)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hw0.le] at h1
      have h2 : (1 / 2 : ℝ) ^ (-(1 : ℝ) / 2) ≤ 2 := by
        rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num),
          one_div, Real.inv_rpow (by norm_num), inv_inv, ← one_div, ← Real.sqrt_eq_rpow]
        have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        nlinarith [Real.sqrt_nonneg 2]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hw0.le _))
    calc ‖E z‖
        ≤ 10 * Real.exp z.re * ‖z‖ ^ (-(3 : ℝ) / 2) + 10 * ‖z‖ ^ (-(1 : ℝ) / 2) := h0
      _ ≤ 10 * (2 * Real.exp w.re) * (3 * ‖w‖ ^ (-(3 : ℝ) / 2)) +
            10 * (2 * ‖w‖ ^ (-(1 : ℝ) / 2)) := by gcongr
      _ ≤ 60 * (Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2) + ‖w‖ ^ (-(1 : ℝ) / 2)) := by
          have h1 : 0 ≤ Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2) := by positivity
          have h2 : 0 ≤ ‖w‖ ^ (-(1 : ℝ) / 2) := by positivity
          linarith
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0 : ℝ) < 1 / 2) hE_diff hE_sphere
  have hE_d : deriv E w = besselIC 1 w - besselOneTerm w * (1 - 1 / (2 * w)) :=
    ((hasDerivAt_besselIC_zero w).sub (hasDerivAt_besselOneTerm (by linarith))).deriv
  rw [hE_d] at hcauchy
  have hcorr : ‖besselOneTerm w / (2 * w)‖ ≤ Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2) := by
    rw [norm_div, norm_mul, Complex.norm_ofNat, norm_besselOneTerm hwne]
    have hpi : 1 ≤ √(2 * π) := by rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
    have hrpow : (‖w‖ ^ (1 / 2 : ℝ) * ‖w‖)⁻¹ = ‖w‖ ^ (-(3 : ℝ) / 2) := by
      calc (‖w‖ ^ (1 / 2 : ℝ) * ‖w‖)⁻¹
          = (‖w‖ ^ (1 / 2 : ℝ) * ‖w‖ ^ (1 : ℝ))⁻¹ := by rw [Real.rpow_one]
        _ = (‖w‖ ^ (3 / 2 : ℝ))⁻¹ := by rw [← Real.rpow_add hw0]; norm_num
        _ = ‖w‖ ^ (-(3 : ℝ) / 2) := by rw [← Real.rpow_neg hw0.le]; congr 1; norm_num
    calc Real.exp w.re / (√(2 * π) * ‖w‖ ^ (1 / 2 : ℝ)) / (2 * ‖w‖)
        = (1 / (2 * √(2 * π))) * Real.exp w.re * (‖w‖ ^ (1 / 2 : ℝ) * ‖w‖)⁻¹ := by
          field_simp [hw0.ne', (Real.rpow_pos_of_pos hw0 _).ne']
      _ = (1 / (2 * √(2 * π))) * Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2) := by rw [hrpow]
      _ ≤ 1 * Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2) := by
          gcongr; rw [div_le_one (by positivity)]; linarith
      _ = Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2) := by ring
  have hsplit : besselIC 1 w - besselOneTerm w =
      (besselIC 1 w - besselOneTerm w * (1 - 1 / (2 * w))) - besselOneTerm w / (2 * w) := by
    field_simp [hwne]; ring
  rw [hsplit]
  calc ‖(besselIC 1 w - besselOneTerm w * (1 - 1 / (2 * w))) - besselOneTerm w / (2 * w)‖
      ≤ ‖besselIC 1 w - besselOneTerm w * (1 - 1 / (2 * w))‖ + ‖besselOneTerm w / (2 * w)‖ :=
        norm_sub_le _ _
    _ ≤ 60 * (Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2) + ‖w‖ ^ (-(1 : ℝ) / 2)) / (1 / 2) +
          Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2) := add_le_add hcauchy hcorr
    _ ≤ 130 * (Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2) + ‖w‖ ^ (-(1 : ℝ) / 2)) := by
        have h1 : 0 ≤ Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2) := by positivity
        have h2 : 0 ≤ ‖w‖ ^ (-(1 : ℝ) / 2) := by positivity
        linarith

/-- **Complex right-half-plane leading asymptotic of `I_n` (`n : ℕ`)** (Step A4a):
for every `n : ℕ`, there exists `C > 0` such that for all `w : ℂ` with `2 ≤ w.re` and `18 ≤ ‖w‖`:
`‖besselIC n w - besselOneTerm w‖ ≤ C * (e^{Re w} ‖w‖^{-3/2} + ‖w‖^{-1/2})`. -/
theorem besselIC_leading_sharp (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : ℂ}, 2 ≤ w.re → 18 ≤ ‖w‖ →
      ‖besselIC n w - besselOneTerm w‖ ≤
        C * (Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2) + ‖w‖ ^ (-(1 : ℝ) / 2)) := by
  -- Strong induction on `n`
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      refine ⟨10, by norm_num, fun {w} hw hwn => ?_⟩
      have h0 := besselIC_zero_leading_sharp (by linarith) (by linarith)
      linarith
    | 1 =>
      exact ⟨130, by norm_num, fun {w} hw hwn => besselIC_one_leading_sharp hw hwn⟩
    | k + 2 =>
      obtain ⟨Ck, hCk_pos, hCk⟩ := ih k (by omega)
      let C_new : ℝ := Ck + 2 * ((k : ℝ) + 1) * (10 + ((k + 1 : ℕ) : ℝ) * π)
      refine ⟨C_new, by positivity, fun {w} hw hwn => ?_⟩
      have hw0 : 0 < ‖w‖ := by linarith
      have hwne : w ≠ 0 := norm_ne_zero_iff.mp hw0.ne'
      rw [besselIC_recurrence k hwne]
      have hrearr : besselIC k w - 2 * ((k : ℂ) + 1) / w * besselIC (k + 1) w - besselOneTerm w =
          (besselIC k w - besselOneTerm w) - (2 * ((k : ℂ) + 1) / w) * besselIC (k + 1) w := by ring
      rw [hrearr]
      have h1 := hCk hw hwn
      have h2 := besselIC_strip_decay (k + 1) (by linarith) (by linarith)
      have hnorm_fac : ‖(2 * ((k : ℂ) + 1) / w)‖ = 2 * ((k : ℝ) + 1) / ‖w‖ := by
        rw [norm_div, norm_mul, Complex.norm_ofNat]
        have : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hmul : ‖(2 * ((k : ℂ) + 1) / w) * besselIC (k + 1) w‖ ≤
          (2 * ((k : ℝ) + 1) * (10 + ((k + 1 : ℕ) : ℝ) * π)) *
            (Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2)) := by
        rw [norm_mul, hnorm_fac]
        have hr : ‖w‖ ^ (-(1 : ℝ) / 2) / ‖w‖ = ‖w‖ ^ (-(3 : ℝ) / 2) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hw0]; congr 1; norm_num
        calc (2 * ((k : ℝ) + 1) / ‖w‖) * ‖besselIC (k + 1) w‖
            ≤ (2 * ((k : ℝ) + 1) / ‖w‖) *
                ((10 + ((k + 1 : ℕ) : ℝ) * π) * Real.exp w.re * ‖w‖ ^ (-(1 : ℝ) / 2)) := by
              gcongr
          _ = (2 * ((k : ℝ) + 1) * (10 + ((k + 1 : ℕ) : ℝ) * π)) *
                (Real.exp w.re * (‖w‖ ^ (-(1 : ℝ) / 2) / ‖w‖)) := by ring
          _ = (2 * ((k : ℝ) + 1) * (10 + ((k + 1 : ℕ) : ℝ) * π)) *
                (Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2)) := by rw [hr]
      calc ‖(besselIC k w - besselOneTerm w) - (2 * ((k : ℂ) + 1) / w) * besselIC (k + 1) w‖
          ≤ ‖besselIC k w - besselOneTerm w‖ + ‖(2 * ((k : ℂ) + 1) / w) * besselIC (k + 1) w‖ :=
            norm_sub_le _ _
        _ ≤ Ck * (Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2) + ‖w‖ ^ (-(1 : ℝ) / 2)) +
              (2 * ((k : ℝ) + 1) * (10 + ((k + 1 : ℕ) : ℝ) * π)) *
                (Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2)) := add_le_add h1 hmul
        _ ≤ C_new * (Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2) + ‖w‖ ^ (-(1 : ℝ) / 2)) := by
            dsimp [C_new]
            have hnn : 0 ≤ ‖w‖ ^ (-(1 : ℝ) / 2) := by positivity
            nlinarith [mul_nonneg (show 0 ≤ 2 * ((k : ℝ) + 1) * (10 + ((k + 1 : ℕ) : ℝ) * π) by positivity) hnn]

end

end FormalResearch.ModularBootstrap.GeneralWeight

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.besselIC_strip_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.besselIC_strip_decay

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.besselIC_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.besselIC_recurrence

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.besselIC_leading_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.besselIC_leading_sharp
