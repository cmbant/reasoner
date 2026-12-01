module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatPterm
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatDom
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxErr

/-! # A5 step (3.2b): the `P` term integrates to `O(c^{-4/3} log c)`

`pterm_integral`: with `W` of size `A_0` and `W'` of size `A_1` (`W = -(√π/2^{2/3}) pw C_pre c^{1/3}`), `v' >= 1/(μ c^{-2/3})`, `|v''| <= K_v c^{2/3}`,
`τ` with `|τ'| <= T_t c^{-2/3} log c`, and the window ends `v lo <= -1`, `-V' c^{2/3} <= v lo`, `1 <= v hi <= V' c^{2/3}`, `v hi >= K_b c^{2/3}`, `-v lo >= K_l c^{2/3}`:
`∫_lo^hi W ∂_vP(v, τ) dx` is interval integrable and `|·| <= K c^{-4/3} log c`.  One integration by parts in `x` (`pterm_ibp`), with `u = W / v'`.
Class: proved. -/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatPtermInt

open UpperDesign FormalResearch.Special UpperA5WindowLaplace UpperA5HatDvX UpperA5HatCalc UpperA5GxCalc UpperA5HatJ32
  UpperA5HatDom UpperA5HatPterm UpperA5HatPtermIbp UpperA5HatPprim

theorem aesm_div {f g : ℝ → ℝ} {μ : Measure ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun x => f x / g x) μ :=
  (hf.aemeasurable.div hg.aemeasurable).aestronglyMeasurable

theorem onePlus_inv_le_invC (w : ℝ) : (1 + max w 0)⁻¹ ≤ invC w := by
  unfold invC
  refine inv_anti₀ (lt_of_lt_of_le one_pos (le_max_right _ _)) (max_le ?_ ?_)
  · linarith only [le_max_left w 0]
  · linarith only [le_max_right w 0]

theorem onePlus_rpow_le_invSqrtC (w : ℝ) : (1 + max w 0) ^ (-(1 / 2) : ℝ) ≤ invSqrtC w := by
  have hm : 0 ≤ max w 0 := le_max_right _ _
  rw [Real.rpow_neg (by linarith only [hm]), ← Real.sqrt_eq_rpow]
  unfold invSqrtC
  refine inv_anti₀ (Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos (le_max_right _ _))) (Real.sqrt_le_sqrt ?_)
  rcases le_total w 1 with h | h
  · rw [max_eq_right h]; linarith only [hm]
  · rw [max_eq_left h]; have := le_max_left w 0; linarith only [this]

theorem onePlus_rpow_le_one (w : ℝ) : (1 + max w 0) ^ (-(1 / 2) : ℝ) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [le_max_right w 0]) (by norm_num)

theorem exp_lobe_le {C w : ℝ} (hC : 0 < C) (hw : w ≤ -1) :
    Real.exp (-(|w| ^ (3 / 2 : ℝ) / C)) ≤ lobeC C w := by
  have hv1 : 1 ≤ |w| := by rw [abs_of_nonpos (by linarith only [hw])]; linarith only [hw]
  have h1 : |w| ≤ |w| ^ (3 / 2 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hv1 (show (1 : ℝ) ≤ 3 / 2 by norm_num)
    simpa using this
  unfold lobeC
  apply Real.exp_le_exp.mpr
  have := div_le_div_of_nonneg_right h1 hC.le
  linarith only [this]

theorem exp_lobe_le_inv {C w : ℝ} (hC : 0 < C) (hw : w ≤ -1) :
    Real.exp (-(|w| ^ (3 / 2 : ℝ) / C)) ≤ C / |w| := by
  have hv1 : 1 ≤ |w| := by rw [abs_of_nonpos (by linarith only [hw])]; linarith only [hw]
  have h1 : |w| ≤ |w| ^ (3 / 2 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hv1 (show (1 : ℝ) ≤ 3 / 2 by norm_num)
    simpa using this
  have ht : 0 < |w| / C := by positivity
  have h2 : Real.exp (-(|w| ^ (3 / 2 : ℝ) / C)) ≤ Real.exp (-(|w| / C)) :=
    Real.exp_le_exp.mpr (by have := div_le_div_of_nonneg_right h1 hC.le; linarith only [this])
  have h3 : Real.exp (-(|w| / C)) ≤ C / |w| := by
    have h4 := Real.add_one_le_exp (|w| / C)
    rw [Real.exp_neg]
    have hp : 0 < Real.exp (|w| / C) := Real.exp_pos _
    rw [inv_le_iff_one_le_mul₀ hp]
    have : C / |w| * Real.exp (|w| / C) ≥ C / |w| * (|w| / C + 1) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have e : C / |w| * (|w| / C + 1) = 1 + C / |w| := by field_simp
    have : 0 ≤ C / |w| := by positivity
    linarith only [‹C / |w| * Real.exp (|w| / C) ≥ C / |w| * (|w| / C + 1)›, e, this]
  exact h2.trans h3


theorem pterm_integral (h : E4cAll) (h4b : E4b) (h4bL : E4bLobe)
    {A0 A1 Kv Tt V' μ Kb Kl : ℝ} (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hKv : 0 ≤ Kv) (hTt : 0 ≤ Tt) (hV' : 0 ≤ V')
    (hμ : 0 < μ) (hKb : 0 < Kb) (hKl : 0 < Kl) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {c lo hi : ℝ}, 3 ≤ c → lo ≤ hi → ∀ (v v' v2 Wc Wc' τ τ' : ℝ → ℝ),
      (∀ x ∈ Icc lo hi, HasDerivAt v (v' x) x) → ContinuousOn v' (Icc lo hi) →
      (∀ x ∈ Icc lo hi, 1 ≤ μ * c ^ (-(2 / 3) : ℝ) * v' x) →
      (∀ x ∈ Icc lo hi, HasDerivAt v' (v2 x) x ∧ |v2 x| ≤ Kv * c ^ (2 / 3 : ℝ)) →
      (∀ x ∈ Icc lo hi, HasDerivAt Wc (Wc' x) x) → (∀ x ∈ Icc lo hi, |Wc x| ≤ A0 ∧ |Wc' x| ≤ A1) →
      ContinuousOn τ (Icc lo hi) → (∀ x ∈ Ioo lo hi, HasDerivAt τ (τ' x) x) →
      (∀ x ∈ Icc lo hi, 0 < τ x ∧ τ x < 1) →
      (∀ x ∈ Icc lo hi, |τ' x| ≤ Tt * (c ^ (-(2 / 3) : ℝ) * Real.log c)) →
      v lo ≤ -1 → -(V' * c ^ (2 / 3 : ℝ)) ≤ v lo → 1 ≤ v hi → v hi ≤ V' * c ^ (2 / 3 : ℝ) →
      Kb ≤ v hi * c ^ (-(2 / 3) : ℝ) → Kl ≤ -(v lo) * c ^ (-(2 / 3) : ℝ) →
      IntervalIntegrable (fun x => Wc x * windowPprimDv (v x) (τ x)) volume lo hi ∧
      |∫ x in lo..hi, Wc x * windowPprimDv (v x) (τ x)| ≤ K * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
  obtain ⟨CP, hCP, hP⟩ := id h
  set U1 : ℝ := A1 * μ + A0 * Kv * μ ^ 2 with hU1
  have hU1n : 0 ≤ U1 := by positivity
  set K : ℝ := A0 * μ * CP / Kb + A0 * μ * CP * CP / Kl + U1 * μ * CP * (CP + 3 + V') +
    A0 * μ ^ 2 * CP * Tt * (3 * V' + 2) with hK
  have hKn : 0 ≤ K := by positivity
  refine ⟨K, hKn, ?_⟩
  intro c lo hi hc hlh v v' v2 Wc Wc' τ τ' hvd hv'c hvm hv2 hWd hW hτc hτd hτr hτ' hva hvaV hvb hvbV hvbK hvlK
  have hc0 : 0 < c := by linarith only [hc]
  have hc1 : 1 ≤ c := by linarith only [hc]
  have hℓ := UpperA5GxErr.log_ge_one hc
  set L : ℝ := c ^ (-(1 / 3) : ℝ) with hLdef
  have hL : 0 < L := Real.rpow_pos_of_pos hc0 _
  have hL1 : L ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hL4 : c ^ (-(4 / 3) : ℝ) = L ^ 4 := by
    rw [hLdef, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hL2 : c ^ (-(2 / 3) : ℝ) = L ^ 2 := by
    rw [hLdef, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hL2' : c ^ (2 / 3 : ℝ) = (L ^ 2)⁻¹ := by
    rw [← hL2, ← Real.rpow_neg hc0.le]; norm_num
  set ℓ : ℝ := Real.log c with hℓdef
  rw [hL2] at hvm hτ' hvbK hvlK
  rw [hL2'] at hv2 hvaV hvbV
  rw [hL4]
  have hℓ0 : 0 ≤ ℓ := by linarith only [hℓ]
  have hμL : 0 < μ * L ^ 2 := by positivity
  set m0 : ℝ := 1 / (μ * L ^ 2) with hm0def
  have hm0 : 0 < m0 := by positivity
  have hvmin : ∀ x ∈ Icc lo hi, m0 ≤ v' x := by
    intro x hx
    rw [hm0def, div_le_iff₀ hμL]
    have := hvm x hx
    linarith only [this]
  have hv'pos : ∀ x ∈ Icc lo hi, 0 < v' x := fun x hx => hm0.trans_le (hvmin x hx)
  have hr : ∀ x ∈ Icc lo hi, 1 / v' x ≤ μ * L ^ 2 := by
    intro x hx
    rw [div_le_iff₀ (hv'pos x hx)]
    have := hvm x hx
    linarith only [this]
  have hvcont : ContinuousOn v (Icc lo hi) := fun x hx => (hvd x hx).continuousAt.continuousWithinAt
  have hsm := chart_mono (lo := lo) (hi := hi) hm0 hvd hvmin
  obtain ⟨x0, hx0, hvx0⟩ := intermediate_value_Icc hlh hvcont
    (show (0 : ℝ) ∈ Icc (v lo) (v hi) from ⟨by linarith only [hva], by linarith only [hvb]⟩)
  have hv0 : ∀ x ∈ Icc lo hi, x ≠ x0 → v x ≠ 0 := by
    intro x hx hne hv
    exact hne (hsm.injOn hx hx0 (by rw [hv, hvx0]))
  have hneg : ∀ x ∈ Icc lo x0, v x ≤ 0 := fun x hx => by
    have := hsm.monotoneOn ⟨hx.1, hx.2.trans hx0.2⟩ hx0 hx.2
    rwa [hvx0] at this
  have hpos : ∀ x ∈ Icc x0 hi, 0 ≤ v x := fun x hx => by
    have := hsm.monotoneOn hx0 ⟨hx0.1.trans hx.1, hx.2⟩ hx.1
    rwa [hvx0] at this
  have hlow : ∀ x ∈ Icc x0 hi, m0 * (x - x0) ≤ v x := by
    have hmono : MonotoneOn (fun x => v x - m0 * x) (Icc x0 hi) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x0 hi) ?_ ?_ ?_
      · exact (hvcont.mono (Icc_subset_Icc hx0.1 le_rfl)).sub (continuousOn_const.mul continuousOn_id)
      · intro x hx
        rw [interior_Icc] at hx
        have hxI : x ∈ Icc lo hi := ⟨hx0.1.trans hx.1.le, hx.2.le⟩
        exact ((hvd x hxI).sub ((hasDerivAt_id' x).const_mul m0)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hxI : x ∈ Icc lo hi := ⟨hx0.1.trans hx.1.le, hx.2.le⟩
        have hg : HasDerivAt (fun x => v x - m0 * x) (v' x - m0 * 1) x :=
          (hvd x hxI).sub ((hasDerivAt_id' x).const_mul m0)
        rw [hg.deriv]
        have := hvmin x hxI
        linarith only [this]
    intro x hx
    have := hmono ⟨le_rfl, hx0.2⟩ hx hx.1
    simp only at this
    rw [hvx0] at this
    linarith only [this]
  -- u and u'
  set u : ℝ → ℝ := fun x => Wc x / v' x with hudef
  set u' : ℝ → ℝ := fun x => (Wc' x * v' x - Wc x * v2 x) / v' x ^ 2 with hu'def
  have hud : ∀ x ∈ Icc lo hi, HasDerivAt u (u' x) x := fun x hx =>
    (hWd x hx).div (hv2 x hx).1 (hv'pos x hx).ne'
  have huc : ContinuousOn u (Icc lo hi) := fun x hx => (hud x hx).continuousAt.continuousWithinAt
  have hub : ∀ x ∈ Icc lo hi, |u x| ≤ A0 * (μ * L ^ 2) := by
    intro x hx
    simp only [hudef]
    rw [abs_div, abs_of_pos (hv'pos x hx), div_le_iff₀ (hv'pos x hx)]
    have h1 := (hW x hx).1
    have h2 := hvm x hx
    nlinarith only [h1, h2, hA0]
  have hu'b : ∀ x ∈ Icc lo hi, |u' x| ≤ U1 * L ^ 2 := by
    intro x hx
    have hp := hv'pos x hx
    have hrr := hr x hx
    have hr0 : 0 < 1 / v' x := by positivity
    have e : u' x = Wc' x * (1 / v' x) - Wc x * v2 x * (1 / v' x) ^ 2 := by
      simp only [hu'def]; field_simp
    rw [e]
    have b1 : |Wc' x * (1 / v' x)| ≤ A1 * (μ * L ^ 2) := by
      rw [abs_mul, abs_of_pos hr0]
      exact mul_le_mul (hW x hx).2 hrr hr0.le hA1
    have b2 : |Wc x * v2 x * (1 / v' x) ^ 2| ≤ A0 * (Kv * (L ^ 2)⁻¹) * (μ * L ^ 2) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hr0 2)]
      have := (hv2 x hx).2
      have hv2b : |v2 x| ≤ Kv * (L ^ 2)⁻¹ := this
      have hsq : (1 / v' x) ^ 2 ≤ (μ * L ^ 2) ^ 2 := pow_le_pow_left₀ hr0.le hrr 2
      have : |Wc x| * |v2 x| ≤ A0 * (Kv * (L ^ 2)⁻¹) :=
        mul_le_mul (hW x hx).1 hv2b (abs_nonneg _) hA0
      exact mul_le_mul this hsq (by positivity) (by positivity)
    have e2 : A0 * (Kv * (L ^ 2)⁻¹) * (μ * L ^ 2) ^ 2 = A0 * Kv * μ ^ 2 * L ^ 2 := by
      field_simp
    have := abs_sub (Wc' x * (1 / v' x)) (Wc x * v2 x * (1 / v' x) ^ 2)
    have e3 : U1 * L ^ 2 = A1 * (μ * L ^ 2) + A0 * Kv * μ ^ 2 * L ^ 2 := by rw [hU1]; ring
    linarith only [this, b1, b2, e2, e3]
  -- Pt bounds
  set Pt : ℝ → ℝ := fun x => Pprim (v x) (τ x) with hPtdef
  have hPt1 : ∀ x ∈ Icc lo hi, |Pt x| ≤ CP * (1 + max (v x) 0)⁻¹ := fun x hx =>
    ((hP (τ x) (hτr x hx).1 (hτr x hx).2.le).1 (v x)).1
  have hPtau1 : ∀ x ∈ Icc lo hi,
      |deriv (fun t => Pprim (v x) t) (τ x)| ≤ CP * (1 + max (v x) 0) ^ (-(1 / 2) : ℝ) := fun x hx =>
    ((hP (τ x) (hτr x hx).1 (hτr x hx).2.le).1 (v x)).2
  have hPtl : ∀ x ∈ Icc lo hi, v x ≤ -1 → |Pt x| ≤ CP * lobeC CP (v x) := by
    intro x hx hv
    have := ((hP (τ x) (hτr x hx).1 (hτr x hx).2.le).2.1 (v x) hv).1
    exact this.trans (mul_le_mul_of_nonneg_left (exp_lobe_le hCP hv) hCP.le)
  have hPtr : ∀ x ∈ Icc lo hi, |Pt x| ≤ CP * invC (v x) := fun x hx =>
    (hPt1 x hx).trans (mul_le_mul_of_nonneg_left (onePlus_inv_le_invC _) hCP.le)
  have hPt0 : ∀ x ∈ Icc lo hi, |Pt x| ≤ CP := fun x hx =>
    (hPt1 x hx).trans (mul_le_of_le_one_right hCP.le (inv_le_one_of_one_le₀ (by linarith only [le_max_right (v x) 0])))
  have hPtau0 : ∀ x ∈ Icc lo hi, |deriv (fun t => Pprim (v x) t) (τ x)| ≤ CP := fun x hx =>
    (hPtau1 x hx).trans (mul_le_of_le_one_right hCP.le (onePlus_rpow_le_one _))
  have hPtaus : ∀ x ∈ Icc lo hi, |deriv (fun t => Pprim (v x) t) (τ x)| ≤ CP * invSqrtC (v x) := fun x hx =>
    (hPtau1 x hx).trans (mul_le_mul_of_nonneg_left (onePlus_rpow_le_invSqrtC _) hCP.le)
  -- measurability
  have hPtc : ContinuousOn Pt (Icc lo hi) := fun x hx =>
    continuousWithinAt_pprim_curve h (hvcont x hx) (hτc x hx) (hτr x hx).1 (hτr x hx).2
  have hv'm : AEStronglyMeasurable v' (volume.restrict (Icc lo hi)) := hv'c.aestronglyMeasurable measurableSet_Icc
  have hWcc : ContinuousOn Wc (Icc lo hi) := fun x hx => (hWd x hx).continuousAt.continuousWithinAt
  have hWm : AEStronglyMeasurable Wc (volume.restrict (Icc lo hi)) := hWcc.aestronglyMeasurable measurableSet_Icc
  have hWm' : AEStronglyMeasurable Wc' (volume.restrict (Icc lo hi)) := aesm_of_hasDerivAt measurableSet_Icc hWd
  have hv2m : AEStronglyMeasurable v2 (volume.restrict (Icc lo hi)) :=
    aesm_of_hasDerivAt measurableSet_Icc fun x hx => (hv2 x hx).1
  have hu'm : AEStronglyMeasurable u' (volume.restrict (Icc lo hi)) :=
    aesm_div ((hWm'.mul hv'm).sub (hWm.mul hv2m)) (hv'm.pow 2) |>.congr (Eventually.of_forall fun x => rfl)
  have hPtm : AEStronglyMeasurable Pt (volume.restrict (Icc lo hi)) := hPtc.aestronglyMeasurable measurableSet_Icc
  have hvτ' : ∀ x ∈ Ioo lo hi, HasDerivAt v (v' x) x := fun x hx => hvd x (Ioo_subset_Icc_self hx)
  have hud' : ∀ x ∈ Ioo lo hi, HasDerivAt u (u' x) x := fun x hx => hud x (Ioo_subset_Icc_self hx)
  -- the three integrabilities
  have h1 := dv_integrable h h4b h4bL (lo := lo) (x0 := x0) (hi := hi) hx0.1 hx0.2 (v := v) (v' := v') (τ := τ) (u := u)
    (m0 := m0) (Bu := A0 * (μ * L ^ 2)) hm0 hvcont hv'c hτc huc hτr hv0 hlow hneg hub
  have h2 : IntervalIntegrable (fun x => u' x * Pprim (v x) (τ x)) volume lo hi := by
    refine UpperA5HatEodd.intInt_of_bdd (B := U1 * L ^ 2 * CP) hlh (hu'm.mul hPtm) fun x hx => ?_
    rw [abs_mul]
    exact mul_le_mul (hu'b x hx) (hPt0 x hx) (abs_nonneg _) (by positivity)
  have h3 : IntervalIntegrable (fun x => u x * (deriv (fun t => Pprim (v x) t) (τ x) * τ' x)) volume lo hi := by
    have hDm := dv_aesm h hvcont hτc hτr hv0
    have hdPt : AEStronglyMeasurable (fun x => u x * (deriv Pt x - windowPprimDv (v x) (τ x) * v' x))
        (volume.restrict (Icc lo hi)) :=
      (huc.aestronglyMeasurable measurableSet_Icc).mul (((measurable_deriv Pt).aestronglyMeasurable).sub (hDm.mul hv'm))
    refine UpperA5HatEodd.intInt_of_bdd (B := A0 * (μ * L ^ 2) * (CP * (Tt * (L ^ 2 * ℓ)))) hlh ?_ fun x hx => ?_
    · refine hdPt.congr ?_
      have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({lo, hi, x0} : Set ℝ) := (Set.toFinite _).countable.ae_notMem _
      filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Icc] with x hx hxI
      have hxo : x ∈ Ioo lo hi := by
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
        exact ⟨lt_of_le_of_ne hxI.1 (Ne.symm hx.1), lt_of_le_of_ne hxI.2 hx.2.1⟩
      have hxne : x ≠ x0 := by
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
        exact hx.2.2
      have hd := hasDerivAt_pprim_curve h (hvτ' x hxo) (hτd x hxo) (hv0 x hxI hxne) (hτr x hxI).1 (hτr x hxI).2
      have : deriv Pt x = windowPprimDv (v x) (τ x) * v' x + deriv (fun t => Pprim (v x) t) (τ x) * τ' x := hd.deriv
      simp only [this]
      ring
    · rw [abs_mul, abs_mul]
      have := hτ' x hx
      exact mul_le_mul (hub x hx) (mul_le_mul (hPtau0 x hx) this (abs_nonneg _) hCP.le) (by positivity) (by positivity)
  have hibp := pterm_ibp h hx0.1 hx0.2 (v := v) (v' := v') (τ := τ) (τ' := τ') (u := u) (u' := u')
    hvcont hτc huc hvτ' hτd hud' hτr hv0 h1 h2 h3
  -- the target integrand
  have heq : ∀ x ∈ Icc lo hi, Wc x * windowPprimDv (v x) (τ x) = u x * (windowPprimDv (v x) (τ x) * v' x) := by
    intro x hx
    simp only [hudef]
    field_simp [(hv'pos x hx).ne']
  have hcongr : (∫ x in lo..hi, Wc x * windowPprimDv (v x) (τ x)) =
      ∫ x in lo..hi, u x * (windowPprimDv (v x) (τ x) * v' x) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le hlh] at hx; exact heq x hx
  refine ⟨h1.congr ?_, ?_⟩
  · intro x hx
    rw [uIoc_of_le hlh] at hx
    exact (heq x ⟨hx.1.le, hx.2⟩).symm
  rw [hcongr, hibp]
  -- boundary terms
  have hlohi : lo ∈ Icc lo hi := ⟨le_rfl, hlh⟩
  have hhihi : hi ∈ Icc lo hi := ⟨hlh, le_rfl⟩
  have hvhi0 : 0 < v hi := by linarith only [hvb]
  have B1 : |u hi * Pprim (v hi) (τ hi)| ≤ A0 * μ * CP / Kb * L ^ 4 := by
    rw [abs_mul]
    have h1 : |Pt hi| ≤ CP * (L ^ 2 / Kb) := by
      refine (hPt1 hi hhihi).trans (mul_le_mul_of_nonneg_left ?_ hCP.le)
      rw [max_eq_left hvhi0.le, inv_eq_one_div, div_le_div_iff₀ (by linarith only [hvhi0]) hKb]
      nlinarith only [hvbK, hL, hvhi0, sq_nonneg L]
    calc |u hi| * |Pprim (v hi) (τ hi)| ≤ (A0 * (μ * L ^ 2)) * (CP * (L ^ 2 / Kb)) :=
          mul_le_mul (hub hi hhihi) h1 (abs_nonneg _) (by positivity)
      _ = A0 * μ * CP / Kb * L ^ 4 := by field_simp
  have B2 : |u lo * Pprim (v lo) (τ lo)| ≤ A0 * μ * CP * CP / Kl * L ^ 4 := by
    rw [abs_mul]
    have hvl : 0 < -(v lo) := by linarith only [hva]
    have h1 : |Pt lo| ≤ CP * (CP * L ^ 2 / Kl) := by
      have := ((hP (τ lo) (hτr lo hlohi).1 (hτr lo hlohi).2.le).2.1 (v lo) hva).1
      refine this.trans (mul_le_mul_of_nonneg_left ((exp_lobe_le_inv hCP hva).trans ?_) hCP.le)
      rw [abs_of_neg (by linarith only [hva]), div_le_div_iff₀ hvl hKl]
      nlinarith only [hvlK, hCP]
    calc |u lo| * |Pprim (v lo) (τ lo)| ≤ (A0 * (μ * L ^ 2)) * (CP * (CP * L ^ 2 / Kl)) :=
          mul_le_mul (hub lo hlohi) h1 (abs_nonneg _) (by positivity)
      _ = A0 * μ * CP * CP / Kl * L ^ 4 := by field_simp
  -- generic pointwise-times-v'
  have hpt : ∀ (f : ℝ → ℝ) (E Bv : ℝ), 0 ≤ E → 0 ≤ Bv → ∀ x ∈ Icc lo hi, |f x| ≤ E * Bv →
      ‖f x‖ ≤ (E * (μ * L ^ 2)) * Bv * v' x := by
    intro f E Bv hE hB x hx hf
    rw [Real.norm_eq_abs]
    have h2 := hvm x hx
    have : 0 ≤ E * Bv := mul_nonneg hE hB
    nlinarith only [hf, h2, this]
  -- the `u' P` integral
  have hhv : v hi ≤ V' / L ^ 2 := by rw [div_eq_mul_inv]; exact hvbV
  have hlog := log_le_chart hc hLdef hvb hhv
  have B3 : |∫ x in lo..hi, u' x * Pprim (v x) (τ x)| ≤ U1 * μ * CP * (CP + 3 + V') * L ^ 4 * ℓ := by
    set E1 : ℝ := U1 * L ^ 2 * CP with hE1
    have hE1n : 0 ≤ E1 := by positivity
    have hseg := seg_integral (v := v) (v' := v') hlh hm0 hvd hv'c hvmin hva (by linarith only [hvb])
      (Bl := fun w => E1 * (μ * L ^ 2) * lobeC CP w) (Br := fun w => E1 * (μ * L ^ 2) * invC w)
      (continuous_const.mul (lobeC_continuous CP)) (continuous_const.mul invC_continuous)
      (fun w => by have := lobeC_nonneg CP w; positivity) (fun w => by have := invC_nonneg w; positivity)
      (fun x => u' x * Pprim (v x) (τ x))
      (fun x hx hv => by
        refine hpt (fun x => u' x * Pprim (v x) (τ x)) E1 (lobeC CP (v x)) hE1n (lobeC_nonneg _ _) x hx ?_
        rw [abs_mul]
        calc |u' x| * |Pprim (v x) (τ x)| ≤ (U1 * L ^ 2) * (CP * lobeC CP (v x)) :=
              mul_le_mul (hu'b x hx) (hPtl x hx hv) (abs_nonneg _) (by positivity)
          _ = E1 * lobeC CP (v x) := by rw [hE1]; ring)
      (fun x hx _ => by
        refine hpt (fun x => u' x * Pprim (v x) (τ x)) E1 (invC (v x)) hE1n (invC_nonneg _) x hx ?_
        rw [abs_mul]
        calc |u' x| * |Pprim (v x) (τ x)| ≤ (U1 * L ^ 2) * (CP * invC (v x)) :=
              mul_le_mul (hu'b x hx) (hPtr x hx) (abs_nonneg _) (by positivity)
          _ = E1 * invC (v x) := by rw [hE1]; ring)
    rw [← Real.norm_eq_abs]
    refine hseg.trans ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have j1 := int_lobe_left hCP hva
    have j2 := int_invC_neg1 hvb
    have hK1 : 0 ≤ E1 * (μ * L ^ 2) := by positivity
    have e1 := mul_le_mul_of_nonneg_left j1 hK1
    have e2 := mul_le_mul_of_nonneg_left j2 hK1
    have e3 : E1 * (μ * L ^ 2) * (CP + (2 + Real.log (v hi))) ≤
        U1 * μ * CP * (CP + 3 + V') * L ^ 4 * ℓ := by
      have hh : CP + (2 + Real.log (v hi)) ≤ (CP + 3 + V') * ℓ := by
        nlinarith only [hlog, hℓ, hCP]
      have := mul_le_mul_of_nonneg_left hh hK1
      have e : E1 * (μ * L ^ 2) * ((CP + 3 + V') * ℓ) = U1 * μ * CP * (CP + 3 + V') * L ^ 4 * ℓ := by
        rw [hE1]; ring
      linarith only [this, e]
    nlinarith only [e1, e2, e3]
  -- the `u P_τ τ'` integral
  have B4 : |∫ x in lo..hi, u x * (deriv (fun t => Pprim (v x) t) (τ x) * τ' x)| ≤
      A0 * μ ^ 2 * CP * Tt * (3 * V' + 2) * L ^ 4 * ℓ := by
    set E2 : ℝ := A0 * (μ * L ^ 2) * CP * (Tt * (L ^ 2 * ℓ)) with hE2
    have hE2n : 0 ≤ E2 := by positivity
    have hbound : ∀ x ∈ Icc lo hi, ∀ Bv : ℝ, 0 ≤ Bv → |deriv (fun t => Pprim (v x) t) (τ x)| ≤ CP * Bv →
        |u x * (deriv (fun t => Pprim (v x) t) (τ x) * τ' x)| ≤ E2 * Bv := by
      intro x hx Bv hBv hB
      rw [abs_mul, abs_mul]
      have h3 := mul_le_mul hB (hτ' x hx) (abs_nonneg _) (by positivity)
      have h4 := mul_le_mul (hub x hx) h3 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      refine h4.trans (le_of_eq ?_)
      rw [hE2]; ring
    set g : ℝ → ℝ := fun x => u x * (deriv (fun t => Pprim (v x) t) (τ x) * τ' x) with hg
    have hseg := seg_integral (v := v) (v' := v') hlh hm0 hvd hv'c hvmin hva (by linarith only [hvb])
      (Bl := fun _ => E2 * (μ * L ^ 2) * 1) (Br := fun w => E2 * (μ * L ^ 2) * invSqrtC w)
      continuous_const (continuous_const.mul invSqrtC_continuous)
      (fun w => by positivity) (fun w => by have := invSqrtC_nonneg w; positivity)
      g
      (fun x hx _ => hpt g E2 1 hE2n zero_le_one x hx (hbound x hx 1 zero_le_one (by simpa using hPtau0 x hx)))
      (fun x hx _ => hpt g E2 (invSqrtC (v x)) hE2n (invSqrtC_nonneg _) x hx
        (hbound x hx _ (invSqrtC_nonneg _) (hPtaus x hx)))
    rw [← Real.norm_eq_abs]
    refine hseg.trans ?_
    have hI1 : ∫ w in (v lo)..(-1), E2 * (μ * L ^ 2) * (1 : ℝ) = (-1 - v lo) * (E2 * (μ * L ^ 2) * 1) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hI2 : ∫ w in (-1)..(v hi), E2 * (μ * L ^ 2) * invSqrtC w =
        E2 * (μ * L ^ 2) * ∫ w in (-1)..(v hi), invSqrtC w := intervalIntegral.integral_const_mul _ _
    rw [hI1, hI2]
    have j2 := int_invSqrtC_neg1 hvb
    have hK2 : 0 ≤ E2 * (μ * L ^ 2) := by positivity
    have e2 := mul_le_mul_of_nonneg_left j2 hK2
    have hIi : 1 ≤ (L ^ 2)⁻¹ := by
      rw [one_le_inv₀ (by positivity)]
      nlinarith only [hL1, hL]
    have hsq : Real.sqrt (v hi) ≤ V' * (L ^ 2)⁻¹ :=
      (Real.sqrt_le_iff.mpr ⟨by linarith only [hvb], by nlinarith only [hvb]⟩ : Real.sqrt (v hi) ≤ v hi).trans hvbV
    have hsum : (-1 - v lo) + (2 + 2 * Real.sqrt (v hi)) ≤ (3 * V' + 2) * (L ^ 2)⁻¹ := by
      nlinarith only [hvaV, hsq, hIi, hV']
    have e3 := mul_le_mul_of_nonneg_left hsum hK2
    have e4 : E2 * (μ * L ^ 2) * ((3 * V' + 2) * (L ^ 2)⁻¹) = A0 * μ ^ 2 * CP * Tt * (3 * V' + 2) * L ^ 4 * ℓ := by
      rw [hE2]; field_simp
    nlinarith only [e2, e3, e4]
  have hfin := abs_sub (u hi * Pprim (v hi) (τ hi) - u lo * Pprim (v lo) (τ lo) - ∫ x in lo..hi, u' x * Pprim (v x) (τ x))
    (∫ x in lo..hi, u x * (deriv (fun t => Pprim (v x) t) (τ x) * τ' x))
  have hfin2 := abs_sub (u hi * Pprim (v hi) (τ hi) - u lo * Pprim (v lo) (τ lo))
    (∫ x in lo..hi, u' x * Pprim (v x) (τ x))
  have hfin3 := abs_sub (u hi * Pprim (v hi) (τ hi)) (u lo * Pprim (v lo) (τ lo))
  have hL4ℓ : L ^ 4 ≤ L ^ 4 * ℓ := le_mul_of_one_le_right (by positivity) hℓ
  have t1 : A0 * μ * CP / Kb * L ^ 4 ≤ A0 * μ * CP / Kb * (L ^ 4 * ℓ) :=
    mul_le_mul_of_nonneg_left hL4ℓ (by positivity)
  have t2 : A0 * μ * CP * CP / Kl * L ^ 4 ≤ A0 * μ * CP * CP / Kl * (L ^ 4 * ℓ) :=
    mul_le_mul_of_nonneg_left hL4ℓ (by positivity)
  have hKe : K * (L ^ 4 * ℓ) = A0 * μ * CP / Kb * (L ^ 4 * ℓ) + A0 * μ * CP * CP / Kl * (L ^ 4 * ℓ) +
      U1 * μ * CP * (CP + 3 + V') * L ^ 4 * ℓ + A0 * μ ^ 2 * CP * Tt * (3 * V' + 2) * L ^ 4 * ℓ := by
    rw [hK]; ring
  linarith only [hfin, hfin2, hfin3, B1, B2, B3, B4, t1, t2, hKe]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatPtermInt.pterm_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pterm_integral

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatPtermInt
