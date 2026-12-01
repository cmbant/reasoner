module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIhalfPrimIntegrals
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimatesA5
public import FormalResearch.Special.AiryTransformKernel

/-! Dependence of the Laplace–Airy kernel on the damping parameter. -/

@[expose] public section

open Set MeasureTheory Filter Topology intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowLaplace

open UpperDesign FormalResearch.Special

theorem window_exp_damping_lip {floor s t z : ℝ} (hz : 0 ≤ z) (hs : floor ≤ s) (ht : floor ≤ t) :
    |Real.exp (-(s * z)) - Real.exp (-(t * z))| ≤
      z * Real.exp (-(floor * z)) * |s - t| := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (-(y * z)))
      (-z * Real.exp (-(x * z))) x := by
    simpa only [id_eq, Pi.neg_apply, one_mul, mul_one, mul_comm] using ((hasDerivAt_id x).mul_const z).neg.exp
  have hb : ∀ x ∈ Ici floor, ‖-z * Real.exp (-(x * z))‖ ≤ z * Real.exp (-(floor * z)) := by
    intro x hx
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hz, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hx hz))) hz
  have h := (convex_Ici floor).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivWithinAt) hb (show t ∈ Ici floor from ht) (show s ∈ Ici floor from hs)
  simpa only [Real.norm_eq_abs] using h

/-- On any positive half-line of damping parameters, the Lipschitz constant
for the Laplace kernel is independent of the Airy argument. -/
theorem window_ihalf_damping_lip {floor : ℝ} (hfloor : 0 < floor) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u s t : ℝ, floor ≤ s → floor ≤ t →
      |Ihalf u s - Ihalf u t| ≤ K * |s - t| := by
  let W := airyLaplaceWeight (1 / 2) floor
  have hW : IntegrableOn W (Ioi 0) :=
    integrableOn_airyLaplaceWeight (by norm_num) hfloor
  have hWint : 0 ≤ ∫ z in Ioi (0 : ℝ), W z :=
    setIntegral_nonneg measurableSet_Ioi fun z hz => airyLaplaceWeight_nonneg _ _ (le_of_lt hz)
  refine ⟨3 * √π * (∫ z in Ioi (0 : ℝ), W z), by positivity, ?_⟩
  intro u s t hs ht
  let X := (2 : ℝ) ^ (2 / 3 : ℝ) * u
  let f (a z : ℝ) := airyLaplaceWeight (-(1 / 2)) a z * airyAi (z + X)
  have hint {a : ℝ} (ha : floor ≤ a) : IntegrableOn (f a) (Ioi 0) := by
    have h : -(2 / 3 : ℝ) < a := by linarith only [ha, hfloor]
    simpa only [f, sub_neg_eq_add] using
      (integrableOn_airyLaplaceWeight_mul_airyAi (p := -(1 / 2 : ℝ)) (by norm_num) h (-X))
  have hbound : ∀ z ∈ Ioi (0 : ℝ), |f s z - f t z| ≤ (3 * |s - t|) * W z := by
    intro z hz
    have hz0 : 0 < z := hz
    have hfactor : f s z - f t z =
        (Real.exp (-(s * z)) - Real.exp (-(t * z))) * z ^ (-(1 / 2) : ℝ) * airyAi (z + X) := by
      dsimp only [f, airyLaplaceWeight]
      ring
    rw [hfactor, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hz0.le _)]
    calc
      _ ≤ ((z * Real.exp (-(floor * z)) * |s - t|) * z ^ (-(1 / 2) : ℝ)) * 3 :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right (window_exp_damping_lip hz0.le hs ht) (Real.rpow_nonneg hz0.le _))
          (abs_airyAi_le_three _) (abs_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg hz0.le (Real.exp_pos _).le) (abs_nonneg _))
            (Real.rpow_nonneg hz0.le _))
      _ = _ := by
        have hp : z * z ^ (-(1 / 2) : ℝ) = z ^ (1 / 2 : ℝ) := by
          calc
            z * z ^ (-(1 / 2) : ℝ) = z ^ (1 : ℝ) * z ^ (-(1 / 2) : ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add hz0]; norm_num
        dsimp only [W, airyLaplaceWeight]
        rw [← hp]
        ring
  have hmaj := MeasureTheory.norm_integral_le_of_norm_le (hW.const_mul (3 * |s - t|)) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [Real.norm_eq_abs]
    exact hbound z hz)
  rw [Real.norm_eq_abs, MeasureTheory.integral_const_mul] at hmaj
  change |√π * (∫ z in Ioi (0 : ℝ), f s z) - √π * (∫ z in Ioi (0 : ℝ), f t z)| ≤ _
  rw [← mul_sub, ← MeasureTheory.integral_sub (hint hs) (hint ht), abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hmaj (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowLaplace.window_ihalf_damping_lip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_ihalf_damping_lip

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowLaplace.window_exp_damping_lip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_exp_damping_lip

noncomputable def windowLaplaceMain (v τ : ℝ) : ℝ :=
  if 0 < v then
    √π * ((2 : ℝ) ^ (2 / 3 : ℝ) * v) ^ (-(1 / 2) : ℝ) *
      Real.exp (-((2 : ℝ) ^ (2 / 3 : ℝ) * τ * v))
  else 0

noncomputable def windowPprimDv (v τ : ℝ) : ℝ :=
  -((2 : ℝ) ^ (2 / 3 : ℝ) / √π) * (Ihalf (-v) τ - windowLaplaceMain v τ)

private theorem pprim_partial_lip {a B : ℝ} (ha : 0 < a) (_hB : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v s t : ℝ, |v| ≤ B → a ≤ s → a ≤ t →
      |windowPprimDv v s - windowPprimDv v t| ≤ K * |s - t| := by
  obtain ⟨C, hC, hCbd⟩ := window_ihalf_damping_lip ha
  let b := (2 : ℝ) ^ (2 / 3 : ℝ)
  have hb : 0 < b := by dsimp only [b]; positivity
  let M := √π * √(b * B)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨b / √π * (C + M), by positivity, fun v s t hv hs ht => ?_⟩
  have hmain : |windowLaplaceMain v s - windowLaplaceMain v t| ≤ M * |s - t| := by
    unfold windowLaplaceMain
    split_ifs with hvp
    · let x := b * v
      have hx : 0 < x := mul_pos hb hvp
      have hxM : x ≤ b * B := mul_le_mul_of_nonneg_left ((le_abs_self v).trans hv) hb.le
      have h1 : (2 : ℝ) ^ (2 / 3 : ℝ) * s * v = s * x := by dsimp only [x, b]; ring
      have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) * t * v = t * x := by dsimp only [x, b]; ring
      rw [h1, h2, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √π * x ^ (-(1 / 2) : ℝ))]
      have h := window_exp_damping_lip (floor := 0) hx.le (ha.le.trans hs) (ha.le.trans ht)
      rw [zero_mul, neg_zero, Real.exp_zero, mul_one] at h
      refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ √π * x ^ (-(1 / 2) : ℝ))).trans ?_
      have hxpow : x ^ (-(1 / 2) : ℝ) * x = √x := by
        nth_rw 2 [← Real.rpow_one x]
        rw [← Real.rpow_add hx, Real.sqrt_eq_rpow]
        norm_num
      calc
        _ = (√π * √x) * |s - t| := by rw [← hxpow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxM) (Real.sqrt_nonneg _)) (abs_nonneg _)
    · rw [sub_zero, abs_zero]
      positivity
  unfold windowPprimDv
  have h := hCbd (-v) s t hs ht
  rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ b / √π)]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ b / √π)
  rw [show Ihalf (-v) s - windowLaplaceMain v s - (Ihalf (-v) t - windowLaplaceMain v t) =
    (Ihalf (-v) s - Ihalf (-v) t) - (windowLaplaceMain v s - windowLaplaceMain v t) by ring]
  exact (abs_sub _ _).trans ((add_le_add h hmain).trans_eq (by ring))

/-- The primitive chain rule with a varying damping scale. The mixed
increment is of smaller order than the displacement because the
(v)-partial derivative is locally Lipschitz in damping. -/
theorem hasDerivAt_window_variable_pprim (h : E4cAll) {v τ' : ℝ} {τ : ℝ → ℝ}
    (hv : v ≠ 0) (hτ : HasDerivAt τ τ' v) (hv0 : 0 < τ v) (hv1 : τ v < 1) :
    HasDerivAt (fun w => Pprim w (τ w))
      (windowPprimDv v (τ v) + deriv (fun t => Pprim v t) (τ v) * τ') v := by
  obtain ⟨C, _, hC⟩ := h
  have hpartial {t w : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hw : w ≠ 0) :
      HasDerivAt (fun z => Pprim z t) (windowPprimDv w t) w := (hC t ht0 ht1).2.2.2 w hw
  let a := τ v / 2
  have ha : 0 < a := by dsimp only [a]; positivity
  have hav : a < τ v := by dsimp only [a]; linarith only [hv0]
  let B := |v| + 1
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨K, hK, hLip⟩ := pprim_partial_lip ha hB
  let R (w : ℝ) := (Pprim w (τ w) - Pprim w (τ v)) - (Pprim v (τ w) - Pprim v (τ v))
  have hR : HasDerivAt R 0 v := by
    apply HasDerivAt.of_isLittleO
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hη : 0 < ε / (K + 1) := by positivity
    have hnear : 0 < min (|v| / 2) 1 := lt_min (div_pos (abs_pos.mpr hv) (by norm_num)) one_pos
    have hτrange : ∀ᶠ w in 𝓝 v, τ w ∈ Ioo a 1 :=
      hτ.continuousAt (Ioo_mem_nhds hav hv1)
    have hτnear : ∀ᶠ w in 𝓝 v, |τ w - τ v| < ε / (K + 1) := by
      have h : ∀ᶠ w in 𝓝 v, τ w ∈ Metric.ball (τ v) (ε / (K + 1)) :=
        hτ.continuousAt (Metric.ball_mem_nhds (τ v) hη)
      filter_upwards [h] with w hw
      simpa only [Metric.mem_ball, Real.dist_eq] using hw
    have hrad : ∀ᶠ w in 𝓝 v, |w - v| < min (|v| / 2) 1 := by
      have h : ∀ᶠ w in 𝓝 v, w ∈ Metric.ball v (min (|v| / 2) 1) := Metric.ball_mem_nhds v hnear
      filter_upwards [h] with w hw
      simpa only [Metric.mem_ball, Real.dist_eq] using hw
    filter_upwards [hτrange, hτnear, hrad] with w hwτ hwτ' hwv
    have htclose (t : ℝ) (ht : t ∈ uIcc v w) : |t - v| ≤ |w - v| := by
      have hlo : v - |w - v| ≤ t :=
        (le_min (by linarith only [abs_nonneg (w - v)]) (by linarith only [neg_abs_le (w - v)])).trans ht.1
      have hhi : t ≤ v + |w - v| :=
        ht.2.trans (max_le (by linarith only [abs_nonneg (w - v)]) (by linarith only [le_abs_self (w - v)]))
      exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩
    have htne (t : ℝ) (ht : t ∈ uIcc v w) : t ≠ 0 := by
      rintro rfl
      have hh := htclose 0 ht
      rw [zero_sub, abs_neg] at hh
      have := hwv.trans_le (min_le_left _ _)
      linarith only [hh, this, abs_pos.mpr hv]
    have htB (t : ℝ) (ht : t ∈ uIcc v w) : |t| ≤ B := by
      have hb := hwv.trans_le (min_le_right _ _)
      calc
        |t| = |(t - v) + v| := by rw [sub_add_cancel]
        _ ≤ |t - v| + |v| := abs_add_le _ _
        _ ≤ B := by dsimp only [B]; linarith only [htclose t ht, hb]
    have hh := (convex_uIcc v w).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => Pprim z (τ w) - Pprim z (τ v))
      (f' := fun z => windowPprimDv z (τ w) - windowPprimDv z (τ v)) (C := K * |τ w - τ v|)
      (fun t ht => ((hpartial (ha.trans hwτ.1) hwτ.2.le (htne t ht)).sub
        (hpartial hv0 hv1.le (htne t ht))).hasDerivWithinAt)
      (fun t ht => by rw [Real.norm_eq_abs]; exact hLip t _ _ (htB t ht) hwτ.1.le hav.le)
      left_mem_uIcc right_mem_uIcc
    have hKsmall : K * |τ w - τ v| ≤ ε := by
      have h1 := (le_div_iff₀ (by positivity : 0 < K + 1)).mp hwτ'.le
      nlinarith only [h1, abs_nonneg (τ w - τ v)]
    have hz : R v = 0 := by simp only [R, sub_self]
    rw [smul_zero, hz, sub_zero, sub_zero]
    exact hh.trans (mul_le_mul_of_nonneg_right hKsmall (norm_nonneg _))
  have htbase := hasDerivAt_pprim v (show -(2 / 3 : ℝ) < τ v by linarith only [hv0])
  have ht := ((htbase.congr_deriv htbase.deriv.symm).comp v hτ)
  have hd := (((hpartial hv0 hv1.le hv).add ht).add hR).sub_const (Pprim v (τ v))
  convert hd using 1
  · funext w
    simp only [Pi.add_apply, Function.comp_apply, R]
    ring
  · ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowLaplace.hasDerivAt_window_variable_pprim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_window_variable_pprim

private theorem continuousWithinAt_window_variable_pprim (h : E4cAll) {τ : ℝ → ℝ} {s : Set ℝ} {v : ℝ}
    (hτ : ContinuousWithinAt τ s v) (hv0 : 0 < τ v) (hv1 : τ v < 1) :
    ContinuousWithinAt (fun w => Pprim w (τ w)) s v := by
  obtain ⟨C, hC, h⟩ := h
  have hLip : ∀ w : ℝ, LipschitzOnWith ⟨C, hC.le⟩ (fun t => Pprim w t) (Ioo 0 1) := by
    intro w
    apply (convex_Ioo (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    · intro t ht
      exact (hasDerivAt_pprim w (by linarith only [ht.1])).differentiableAt.differentiableWithinAt.hasDerivWithinAt
    · intro t ht
      change ‖derivWithin (fun t => Pprim w t) (Ioo 0 1) t‖ ≤ C
      rw [derivWithin_of_isOpen isOpen_Ioo ht, Real.norm_eq_abs]
      have hbd := ((h t ht.1 ht.2.le).1 w).2
      exact hbd.trans (mul_le_of_le_one_right hC.le (Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith only [le_max_right w 0]) (by norm_num)))
  have hcont := (h (τ v) hv0 hv1.le).2.2.1.continuousAt (x := v)
  have hgood : ∀ᶠ w in 𝓝[s] v, τ w ∈ Ioo (0 : ℝ) 1 := hτ (Ioo_mem_nhds hv0 hv1)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hτsmall := (Metric.continuousWithinAt_iff.mp hτ) (ε / (2 * C)) (by positivity)
  have hPsmall := (Metric.continuousWithinAt_iff.mp (hcont.continuousWithinAt (s := s))) (ε / 2) (by positivity)
  have hτsmall' : ∀ᶠ w in 𝓝[s] v, dist (τ w) (τ v) < ε / (2 * C) := by
    obtain ⟨δ, hδ, hbound⟩ := hτsmall
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds v hδ)] with w hw hwd
    exact hbound hw hwd
  have hPsmall' : ∀ᶠ w in 𝓝[s] v, dist (Pprim w (τ v)) (Pprim v (τ v)) < ε / 2 := by
    obtain ⟨δ, hδ, hbound⟩ := hPsmall
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds v hδ)] with w hw hwd
    exact hbound hw hwd
  have hres : ∀ᶠ w in 𝓝[s] v, Pprim w (τ w) ∈ Metric.ball (Pprim v (τ v)) ε := by
    filter_upwards [hgood, hτsmall', hPsmall'] with w hw ht he
    change dist (Pprim w (τ w)) (Pprim v (τ v)) < ε
    have hgap := ((hLip w).dist_le_mul (τ w) hw (τ v) ⟨hv0, hv1⟩)
    refine (dist_triangle (Pprim w (τ w)) (Pprim w (τ v)) (Pprim v (τ v))).trans_lt ?_
    have hprod := (lt_div_iff₀ (by positivity : 0 < 2 * C)).mp ht
    change dist (Pprim w (τ w)) (Pprim w (τ v)) ≤ C * dist (τ w) (τ v) at hgap
    nlinarith only [hgap, he, hprod]
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hres
  exact ⟨δ, hδ, fun _ hs hd => hsub ⟨hd, hs⟩⟩

/-- Integration by parts across the origin of the Airy coordinate. Splitting
at zero uses continuity of the primitive and cancels the two internal boundary
terms. -/
theorem window_variable_pprim_ibp (h : E4cAll) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {L L' τ τ' : ℝ → ℝ}
    (hL : ContinuousOn L (Icc a b)) (hτ : ContinuousOn τ (Icc a b))
    (hτrange : ∀ v ∈ Icc a b, 0 < τ v ∧ τ v < 1)
    (hLd : ∀ v ∈ Ioo a b, HasDerivAt L (L' v) v)
    (hτd : ∀ v ∈ Ioo a b, HasDerivAt τ (τ' v) v)
    (h1 : IntervalIntegrable (fun v => L v * windowPprimDv v (τ v)) volume a b)
    (h2 : IntervalIntegrable (fun v => L' v * Pprim v (τ v)) volume a b)
    (h3 : IntervalIntegrable (fun v => L v * (deriv (fun t => Pprim v t) (τ v) * τ' v)) volume a b) :
    (∫ v in a..b, L v * windowPprimDv v (τ v)) =
      L b * Pprim b (τ b) - L a * Pprim a (τ a) -
        (∫ v in a..b, L' v * Pprim v (τ v)) -
          ∫ v in a..b, L v * (deriv (fun t => Pprim v t) (τ v) * τ' v) := by
  let F : ℝ → ℝ := fun v => L v * Pprim v (τ v)
  let F' : ℝ → ℝ := fun v => L v * windowPprimDv v (τ v) + L' v * Pprim v (τ v) +
    L v * (deriv (fun t => Pprim v t) (τ v) * τ' v)
  have hF : ContinuousOn F (Icc a b) := hL.mul (fun v hv =>
    continuousWithinAt_window_variable_pprim h (hτ v hv) (hτrange v hv).1 (hτrange v hv).2)
  have hFder (v : ℝ) (hv : v ∈ Ioo a b) (hv0 : v ≠ 0) : HasDerivAt F (F' v) v := by
    obtain ⟨hvτ, hvτ'⟩ := hτrange v (Ioo_subset_Icc_self hv)
    refine ((hLd v hv).mul (hasDerivAt_window_variable_pprim h hv0 (hτd v hv) hvτ hvτ')).congr_deriv ?_
    dsimp only [F']
    ring
  have hint : IntervalIntegrable F' volume a b := (h1.add h2).add h3
  have hab : a ≤ b := ha.trans hb
  have hleft : IntervalIntegrable F' volume a 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint).mono_set (Ioc_subset_Ioc_right hb)
  have hright : IntervalIntegrable F' volume 0 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint).mono_set (Ioc_subset_Ioc_left ha)
  have hL := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha
    (hF.mono (Icc_subset_Icc_right hb)) (fun x hx =>
      hFder x ⟨hx.1, hx.2.trans_le hb⟩ hx.2.ne) hleft
  have hR := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb
    (hF.mono (Icc_subset_Icc_left ha)) (fun x hx =>
      hFder x ⟨ha.trans_lt hx.1, hx.2⟩ hx.1.ne') hright
  have he : (∫ v in a..b, F' v) = F b - F a := by
    rw [← integral_add_adjacent_intervals hleft hright, hL, hR]
    ring
  dsimp only [F, F'] at he
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2] at he
  linarith only [he]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowLaplace.window_variable_pprim_ibp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_variable_pprim_ibp

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowLaplace
