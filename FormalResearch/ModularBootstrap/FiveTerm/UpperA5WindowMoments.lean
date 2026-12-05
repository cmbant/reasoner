module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Integrable
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowChart
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Absolute moments of the Airy product in the C14 window, from the E8(i) envelope. -/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowMoments

open UpperDesign OuterStrip UpperE8 FormalResearch.Special

/-- On the real line the Airy envelope is at most one. -/
theorem airyEnv_real_le_one (u : ℝ) : airyEnv (u : ℂ) ≤ 1 := by
  unfold airyEnv
  rw [Real.exp_le_one_iff]
  have hre : 0 ≤ ((u : ℂ) ^ (3 / 2 : ℂ)).re := by
    by_cases hu : u = 0
    · subst hu; simp
    · rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hu), Complex.exp_re]
      refine mul_nonneg (Real.exp_pos _).le ?_
      rw [show (Complex.log (u : ℂ) * (3 / 2 : ℂ)).im = Complex.arg (u : ℂ) * (3 / 2) by
        simp [Complex.log_im, Complex.mul_im]]
      rcases lt_or_gt_of_ne hu with h | h
      · rw [Complex.arg_ofReal_of_neg h, show π * (3 / 2 : ℝ) = 3 * π / 2 by ring]
        have : Real.cos (3 * π / 2) = 0 := by
          rw [show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two]; simp
        rw [this]
      · rw [Complex.arg_ofReal_of_nonneg h.le]; simp
  linarith only [hre]

/-- The substitution `u = -κ σ(x)` for a continuous integrand. -/
theorem window_change_of_variables {lo hi κ : ℝ} {σ σ' f : ℝ → ℝ} (hlo : lo ≤ hi)
    (hf : Continuous f) (hσ : ∀ x ∈ Icc lo hi, HasDerivAt σ (σ' x) x)
    (hσ' : ContinuousOn σ' (Icc lo hi)) :
    ∫ x in lo..hi, f (-(κ * σ x)) * (κ * σ' x) =
      ∫ u in (-(κ * σ hi))..(-(κ * σ lo)), f u := by
  have hφ : ∀ x ∈ uIcc lo hi, HasDerivAt (fun x => -(κ * σ x)) (-(κ * σ' x)) x := by
    intro x hx
    rw [uIcc_of_le hlo] at hx
    exact ((hσ x hx).const_mul κ).neg
  have hφ' : ContinuousOn (fun x => -(κ * σ' x)) (uIcc lo hi) := by
    rw [uIcc_of_le hlo]; exact (continuousOn_const.mul hσ').neg
  have h := intervalIntegral.integral_comp_mul_deriv' hφ hφ' hf.continuousOn
  have h2 : ∫ x in lo..hi, f (-(κ * σ x)) * (κ * σ' x) =
      -∫ x in lo..hi, (f ∘ fun x => -(κ * σ x)) x * -(κ * σ' x) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Function.comp]
    ring
  rw [h2, h, intervalIntegral.integral_symm, neg_neg]

/-- Elementary primitive of `(1 + u)^(s-1)` on `[0, R]`. -/
theorem integral_one_add_rpow {s R : ℝ} (hs : s ≠ 0) (hR : 0 ≤ R) :
    ∫ u in (0 : ℝ)..R, (1 + u) ^ (s - 1) = ((1 + R) ^ s - 1) / s := by
  have hd : ∀ u ∈ uIcc (0 : ℝ) R, HasDerivAt (fun u : ℝ => (1 + u) ^ s / s) ((1 + u) ^ (s - 1)) u := by
    intro u hu
    rw [uIcc_of_le hR] at hu
    have h1 : 0 < 1 + u := by linarith only [hu.1]
    have := (((hasDerivAt_id u).const_add 1).rpow_const (p := s) (Or.inl h1.ne')).div_const s
    refine this.congr_deriv ?_
    simp only [id_eq]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp only [add_zero, Real.one_rpow]
    ring
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hR]
    intro u hu
    have h1 : 0 < 1 + u := by linarith only [hu.1]
    exact ((Real.continuousAt_rpow_const _ _ (Or.inl h1.ne')).comp
      (continuousAt_const.add continuousAt_id)).continuousWithinAt

/-- The even weight `(1 + |u|)^(s-1)` over a subinterval of `[-R, R]`. -/
theorem integral_one_add_abs_rpow_le {s R α β : ℝ} (hs : s ≠ 0) (hR : 0 ≤ R) (hα : -R ≤ α)
    (hαβ : α ≤ β) (hβ : β ≤ R) :
    ∫ u in α..β, (1 + |u|) ^ (s - 1) ≤ 2 * (((1 + R) ^ s - 1) / s) := by
  have hc : Continuous fun u : ℝ => (1 + |u|) ^ (s - 1) :=
    Continuous.rpow_const (by fun_prop) (fun u => Or.inl (by positivity))
  have hnn : ∀ u : ℝ, 0 ≤ (1 + |u|) ^ (s - 1) := fun u => Real.rpow_nonneg (by positivity) _
  have hmono := intervalIntegral.integral_mono_interval (μ := volume)
    (f := fun u : ℝ => (1 + |u|) ^ (s - 1)) hα hαβ hβ
    (Filter.Eventually.of_forall hnn) (hc.intervalIntegrable _ _)
  refine hmono.trans ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-R) 0)
    (hc.intervalIntegrable 0 R)]
  have hneg : ∫ u in (-R)..0, (1 + |u|) ^ (s - 1) = ∫ u in (0 : ℝ)..R, (1 + u) ^ (s - 1) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := R)
      (fun u : ℝ => (1 + |u|) ^ (s - 1))
    rw [neg_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hR] at hu
    simp only [abs_neg, abs_of_nonneg hu.1]
  have hpos : ∫ u in (0 : ℝ)..R, (1 + |u|) ^ (s - 1) = ∫ u in (0 : ℝ)..R, (1 + u) ^ (s - 1) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hR] at hu
    simp only [abs_of_nonneg hu.1]
  rw [hneg, hpos, integral_one_add_rpow hs hR]
  ring_nf
  exact le_rfl


/-- The weighted absolute mass of an envelope-bounded profile in the window chart. -/
theorem window_weighted_abs_bound {lo hi κ a b B R : ℝ} {σ σ' g w : ℝ → ℝ} (hlo : lo ≤ hi)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 0 ≤ B) (hR : 0 ≤ R) (hκ : 0 ≤ κ)
    (hg : Continuous g) (hgb : ∀ u, |g u| ≤ B * (1 + |u|) ^ (-(3 / 2) : ℝ))
    (hσ : ∀ x ∈ Icc lo hi, HasDerivAt σ (σ' x) x) (hσ' : ContinuousOn σ' (Icc lo hi))
    (hσ0 : ∀ x ∈ Icc lo hi, 0 ≤ σ' x)
    (hwc : ContinuousOn w (Icc lo hi))
    (hw : ∀ x ∈ Icc lo hi, 0 ≤ w x ∧ w x ≤ a * |-(κ * σ x)| + b)
    (hα : -R ≤ -(κ * σ hi)) (hβ : -(κ * σ lo) ≤ R) :
    ∫ x in lo..hi, |g (-(κ * σ x))| * (κ * σ' x) * w x ≤
      B * (a * (4 * (1 + R) ^ (1 / 2 : ℝ)) + b * 4) := by
  let q : ℝ → ℝ := fun u => (1 + |u|) ^ (-(3 / 2) : ℝ)
  let r : ℝ → ℝ := fun u => (1 + |u|) ^ (-(1 / 2) : ℝ)
  let F : ℝ → ℝ := fun u => B * (a * r u + b * q u)
  have hq : Continuous q := Continuous.rpow_const (by fun_prop) (fun u => Or.inl (by positivity))
  have hr : Continuous r := Continuous.rpow_const (by fun_prop) (fun u => Or.inl (by positivity))
  have hF : Continuous F := by dsimp only [F]; fun_prop
  have hσc : ContinuousOn σ (Icc lo hi) := fun x hx => (hσ x hx).continuousAt.continuousWithinAt
  have hmono : MonotoneOn σ (Icc lo hi) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc lo hi) hσc (f' := σ')
    · intro x hx
      rw [interior_Icc] at hx
      exact (hσ x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact hσ0 x (Ioo_subset_Icc_self hx)
  have hαβ : -(κ * σ hi) ≤ -(κ * σ lo) := by
    have := hmono ⟨le_rfl, hlo⟩ ⟨hlo, le_rfl⟩ hlo
    nlinarith only [this, hκ]
  have hu : ContinuousOn (fun x => -(κ * σ x)) (Icc lo hi) := (continuousOn_const.mul hσc).neg
  have hpt : ∀ u : ℝ, |g u| * (a * |u| + b) ≤ F u := by
    intro u
    have hq0 : 0 ≤ q u := Real.rpow_nonneg (by positivity) _
    have hqr : q u * |u| ≤ r u := by
      have h1 : r u = (1 + |u|) * q u := by
        dsimp only [r, q]
        rw [← Real.rpow_one_add' (by positivity) (by norm_num)]
        norm_num
      rw [h1]
      exact mul_le_mul_of_nonneg_left (by linarith only [abs_nonneg u] : |u| ≤ 1 + |u|) hq0 |>.trans_eq (by ring)
    calc |g u| * (a * |u| + b) ≤ (B * q u) * (a * |u| + b) :=
          mul_le_mul_of_nonneg_right (hgb u) (by positivity)
      _ = B * (a * (q u * |u|) + b * q u) := by ring
      _ ≤ F u := by
          dsimp only [F]
          exact mul_le_mul_of_nonneg_left (by nlinarith only [hqr, ha]) hB
  have hstep : ∫ x in lo..hi, |g (-(κ * σ x))| * (κ * σ' x) * w x ≤
      ∫ x in lo..hi, F (-(κ * σ x)) * (κ * σ' x) := by
    apply intervalIntegral.integral_mono_on hlo
    · exact ((hg.abs.continuousOn.comp hu (fun x _ => Set.mem_univ _)).mul
        (continuousOn_const.mul hσ')).mul hwc |>.intervalIntegrable_of_Icc hlo
    · exact ((hF.continuousOn.comp hu (fun x _ => Set.mem_univ _)).mul
        (continuousOn_const.mul hσ')).intervalIntegrable_of_Icc hlo
    · intro x hx
      obtain ⟨hw0, hw1⟩ := hw x hx
      have hk : 0 ≤ κ * σ' x := mul_nonneg hκ (hσ0 x hx)
      calc |g (-(κ * σ x))| * (κ * σ' x) * w x
          ≤ |g (-(κ * σ x))| * (κ * σ' x) * (a * |-(κ * σ x)| + b) :=
            mul_le_mul_of_nonneg_left hw1 (mul_nonneg (abs_nonneg _) hk)
        _ = (κ * σ' x) * (|g (-(κ * σ x))| * (a * |-(κ * σ x)| + b)) := by ring
        _ ≤ (κ * σ' x) * F (-(κ * σ x)) := mul_le_mul_of_nonneg_left (hpt _) hk
        _ = _ := by ring
  rw [window_change_of_variables hlo hF hσ hσ'] at hstep
  refine hstep.trans ?_
  have hint1 := integral_one_add_abs_rpow_le (s := 1 / 2) (by norm_num) hR hα hαβ hβ
  have hint2 := integral_one_add_abs_rpow_le (s := -(1 / 2)) (by norm_num) hR hα hαβ hβ
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num] at hint1
  rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2) by norm_num] at hint2
  have hsplit : ∫ u in (-(κ * σ hi))..(-(κ * σ lo)), F u =
      B * (a * (∫ u in (-(κ * σ hi))..(-(κ * σ lo)), r u) +
        b * (∫ u in (-(κ * σ hi))..(-(κ * σ lo)), q u)) := by
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((hr.intervalIntegrable _ _).const_mul a) ((hq.intervalIntegrable _ _).const_mul b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hsplit]
  have h1 : ∫ u in (-(κ * σ hi))..(-(κ * σ lo)), r u ≤ 4 * (1 + R) ^ (1 / 2 : ℝ) := by
    have h := hint1
    have hp : 0 ≤ (1 + R) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith only [hR]) _
    refine h.trans ?_
    norm_num
    linarith only [hp]
  have h2 : ∫ u in (-(κ * σ hi))..(-(κ * σ lo)), q u ≤ 4 := by
    have hp : 0 ≤ (1 + R) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith only [hR]) _
    refine hint2.trans ?_
    norm_num
    linarith only [hp]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 ha)
    (mul_le_mul_of_nonneg_left h2 hb)) hB

/-- A lower derivative bound makes the chart expanding. -/
theorem window_chart_expanding {lo hi L : ℝ} {σ : ℝ → ℝ}
    (hσ : ∀ x ∈ Icc lo hi, HasDerivAt σ (deriv σ x) x) (hL : ∀ x ∈ Icc lo hi, L ≤ deriv σ x)
    {x y : ℝ} (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi) : L * |y - x| ≤ |σ y - σ x| := by
  have hc : ContinuousOn σ (Icc lo hi) := fun z hz => (hσ z hz).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ σ (interior (Icc lo hi)) := fun z hz =>
    (hσ z (interior_subset hz)).differentiableAt.differentiableWithinAt
  have key := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc lo hi) hc hd
    (fun z hz => hL z (interior_subset hz))
  rcases le_total x y with h | h
  · have := key x hx y hy h
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact this.trans (le_abs_self _)
  · have := key y hy x hx h
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_sub_comm]
    nlinarith only [this, le_abs_self (σ x - σ y)]

/-- Generic real `(1 + |u|)^(-3/2)` bound from the Airy envelope bound. -/
private theorem wtip_re_abs_le_gen {W : ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h8 : ∀ u : ℂ, ‖W u‖ ≤ C * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) (u : ℝ) :
    |(W (u : ℂ)).re| ≤ C * (1 + |u|) ^ (-(3 / 2) : ℝ) := by
  have h := h8 (u : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  have hq : 0 ≤ C * (1 + |u|) ^ (-(3 / 2) : ℝ) :=
    mul_nonneg hC (Real.rpow_nonneg (by positivity) _)
  calc |(W (u : ℂ)).re| ≤ ‖W (u : ℂ)‖ := Complex.abs_re_le_norm _
    _ ≤ _ := h
    _ ≤ C * (1 + |u|) ^ (-(3 / 2) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (airyEnv_real_le_one u) hq
    _ = _ := mul_one _

/-- The `E8Of (i)` envelope turns into the real `(1+|u|)^(-3/2)` bound over `D : UpperDatum`
(`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem wtip_re_abs_leOf (D : UpperDatum) {P : UpperParams} {c d C : ℝ} (hC : 0 ≤ C)
    (h8 : ∀ u : ℂ, ‖WtipOf D P c d u‖ ≤ C * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) (u : ℝ) :
    |(WtipOf D P c d (u : ℂ)).re| ≤ C * (1 + |u|) ^ (-(3 / 2) : ℝ) :=
  wtip_re_abs_le_gen hC h8 u

/-- The E8(i) envelope turns into the real `(1+|u|)^(-3/2)` bound of the real trace. -/
theorem wtip_re_abs_le {P : UpperParams} {c d C : ℝ} (hC : 0 ≤ C)
    (h8 : ∀ u : ℂ, ‖Wtip P c d u‖ ≤ C * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) (u : ℝ) :
    |(Wtip P c d (u : ℂ)).re| ≤ C * (1 + |u|) ^ (-(3 / 2) : ℝ) :=
  wtip_re_abs_le_gen hC h8 u

/-- Weighted absolute mass of the Airy product on the physical window over `D : UpperDatum`
(`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem window_wtip_weighted_boundOf (D : UpperDatum) (P : UpperParams) {c d C a b R lo hi : ℝ}
    {w : ℝ → ℝ} (hlo : lo ≤ hi) (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 ≤ R)
    (h8 : ∀ u : ℂ, ‖WtipOf D P c d u‖ ≤ C * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u)
    (hσ : ∀ x ∈ Icc lo hi, HasDerivAt (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c)
      (deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) x)
    (hσ' : ContinuousOn (deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c)) (Icc lo hi))
    (hσ0 : ∀ x ∈ Icc lo hi, 0 ≤ deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x)
    (hwc : ContinuousOn w (Icc lo hi))
    (hw : ∀ x ∈ Icc lo hi, 0 ≤ w x ∧
      w x ≤ a * |-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)| + b)
    (hα : -R ≤ -(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c hi))
    (hβ : -(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c lo) ≤ R) :
    ∫ x in lo..hi,
      |(WtipOf D P c d ((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)).re| *
        (kappaComb * deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) * w x ≤
      C * (a * (4 * (1 + R) ^ (1 / 2 : ℝ)) + b * 4) :=
  window_weighted_abs_bound (g := fun u => (WtipOf D P c d (u : ℂ)).re) hlo ha hb hC hR
    kappaComb_pos.le
    ((Complex.continuous_re.comp (UpperE7.continuous_WtipOf D P c d |>.comp Complex.continuous_ofReal)))
    (wtip_re_abs_leOf D hC h8) hσ hσ' hσ0 hwc hw hα hβ

/-- Weighted absolute mass of the Airy product on the physical window. -/
theorem window_wtip_weighted_bound (P : UpperParams) {c d C a b R lo hi : ℝ} {w : ℝ → ℝ}
    (hlo : lo ≤ hi) (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 ≤ R)
    (h8 : ∀ u : ℂ, ‖Wtip P c d u‖ ≤ C * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u)
    (hσ : ∀ x ∈ Icc lo hi, HasDerivAt (sigmaHat P.toCutoffParams c)
      (deriv (sigmaHat P.toCutoffParams c) x) x)
    (hσ' : ContinuousOn (deriv (sigmaHat P.toCutoffParams c)) (Icc lo hi))
    (hσ0 : ∀ x ∈ Icc lo hi, 0 ≤ deriv (sigmaHat P.toCutoffParams c) x)
    (hwc : ContinuousOn w (Icc lo hi))
    (hw : ∀ x ∈ Icc lo hi, 0 ≤ w x ∧
      w x ≤ a * |-(kappaComb * sigmaHat P.toCutoffParams c x)| + b)
    (hα : -R ≤ -(kappaComb * sigmaHat P.toCutoffParams c hi))
    (hβ : -(kappaComb * sigmaHat P.toCutoffParams c lo) ≤ R) :
    ∫ x in lo..hi,
      |(Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re| *
        (kappaComb * deriv (sigmaHat P.toCutoffParams c) x) * w x ≤
      C * (a * (4 * (1 + R) ^ (1 / 2 : ℝ)) + b * 4) :=
  window_weighted_abs_bound (g := fun u => (Wtip P c d (u : ℂ)).re) hlo ha hb hC hR
    kappaComb_pos.le
    ((Complex.continuous_re.comp (UpperE7.continuous_Wtip P c d |>.comp Complex.continuous_ofReal)))
    (wtip_re_abs_le hC h8) hσ hσ' hσ0 hwc hw hα hβ

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowMoments.window_wtip_weighted_boundOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_wtip_weighted_boundOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowMoments.window_wtip_weighted_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_wtip_weighted_bound

/-- Generic first absolute moment bound about `x₀` for any continuous envelope-bounded `W` and
expanding chart `σ`. -/
private theorem window_first_moment_bound_gen {W : ℂ → ℂ} {σ : ℝ → ℝ}
    {c C R lo hi x₀ s₀ : ℝ}
    (hlo : lo ≤ hi) (hC : 0 ≤ C) (hR : 0 ≤ R) (hs₀ : 0 ≤ s₀) (hlam : 0 < lam c)
    (hx₀ : x₀ ∈ Icc lo hi) (hs₀b : |σ x₀| ≤ s₀)
    (hWc : Continuous W)
    (h8 : ∀ u : ℂ, ‖W u‖ ≤ C * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u)
    (hσ : ∀ x ∈ Icc lo hi, HasDerivAt σ (deriv σ x) x)
    (hσ' : ContinuousOn (deriv σ) (Icc lo hi))
    (hL : ∀ x ∈ Icc lo hi, 1 / (4 * lam c) ≤ deriv σ x)
    (hα : -R ≤ -(kappaComb * σ hi))
    (hβ : -(kappaComb * σ lo) ≤ R) :
    ∫ x in lo..hi,
      |(W ((-(kappaComb * σ x) : ℝ) : ℂ)).re| * (kappaComb * deriv σ x) * |x - x₀| ≤
      C * ((4 * lam c / kappaComb) * (4 * (1 + R) ^ (1 / 2 : ℝ)) + (4 * lam c * s₀) * 4) := by
  have hk := kappaComb_pos
  refine window_weighted_abs_bound (g := fun u => (W (u : ℂ)).re) hlo (by positivity) (by positivity)
    hC hR kappaComb_pos.le
    (Complex.continuous_re.comp (hWc.comp Complex.continuous_ofReal))
    (wtip_re_abs_le_gen hC h8) hσ hσ'
    (fun x hx => (by positivity : (0 : ℝ) < 1 / (4 * lam c)).le.trans (hL x hx))
    ((continuous_id.sub continuous_const).abs.continuousOn)
    (fun x hx => ⟨abs_nonneg _, ?_⟩) hα hβ
  have hexp := window_chart_expanding hσ hL hx₀ hx
  have hl4 : 0 < 4 * lam c := by positivity
  have h1 : |x - x₀| ≤ 4 * lam c * |σ x - σ x₀| := by
    have := mul_le_mul_of_nonneg_left hexp hl4.le
    rw [← mul_assoc, show 4 * lam c * (1 / (4 * lam c)) = 1 by field_simp, one_mul] at this
    exact this
  have h2 : |σ x - σ x₀| ≤ |σ x| + s₀ := (abs_sub _ _).trans (by linarith only [hs₀b])
  have h3 : (4 * lam c / kappaComb) * |-(kappaComb * σ x)| = 4 * lam c * |σ x| := by
    rw [abs_neg, abs_mul, abs_of_pos hk]
    field_simp
  rw [h3]
  nlinarith only [h1, h2, hl4]

/-- The first absolute moment about `x₀` of the window over `D : UpperDatum` (`cts:upper-vac`,
`ctu:upper-transfer`). -/
theorem window_first_moment_boundOf (D : UpperDatum) (P : UpperParams) {c d C R lo hi x₀ s₀ : ℝ}
    (hlo : lo ≤ hi) (hC : 0 ≤ C) (hR : 0 ≤ R) (hs₀ : 0 ≤ s₀) (hlam : 0 < lam c)
    (hx₀ : x₀ ∈ Icc lo hi) (hs₀b : |UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x₀| ≤ s₀)
    (h8 : ∀ u : ℂ, ‖WtipOf D P c d u‖ ≤ C * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u)
    (hσ : ∀ x ∈ Icc lo hi, HasDerivAt (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c)
      (deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) x)
    (hσ' : ContinuousOn (deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c)) (Icc lo hi))
    (hL : ∀ x ∈ Icc lo hi, 1 / (4 * lam c) ≤ deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x)
    (hα : -R ≤ -(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c hi))
    (hβ : -(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c lo) ≤ R) :
    ∫ x in lo..hi,
      |(WtipOf D P c d ((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)).re| *
        (kappaComb * deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) * |x - x₀| ≤
      C * ((4 * lam c / kappaComb) * (4 * (1 + R) ^ (1 / 2 : ℝ)) + (4 * lam c * s₀) * 4) :=
  window_first_moment_bound_gen hlo hC hR hs₀ hlam hx₀ hs₀b
    (UpperE7.continuous_WtipOf D P c d) h8 hσ hσ' hL hα hβ

/-- The first absolute moment about `x₀` of the window: `|x - x₀| ≤ 4λ(|σ̂| + s₀)` with the
chart bound `σ̂' ≥ 1/(4λ)`. -/
theorem window_first_moment_bound (P : UpperParams) {c d C R lo hi x₀ s₀ : ℝ}
    (hlo : lo ≤ hi) (hC : 0 ≤ C) (hR : 0 ≤ R) (hs₀ : 0 ≤ s₀) (hlam : 0 < lam c)
    (hx₀ : x₀ ∈ Icc lo hi) (hs₀b : |sigmaHat P.toCutoffParams c x₀| ≤ s₀)
    (h8 : ∀ u : ℂ, ‖Wtip P c d u‖ ≤ C * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u)
    (hσ : ∀ x ∈ Icc lo hi, HasDerivAt (sigmaHat P.toCutoffParams c)
      (deriv (sigmaHat P.toCutoffParams c) x) x)
    (hσ' : ContinuousOn (deriv (sigmaHat P.toCutoffParams c)) (Icc lo hi))
    (hL : ∀ x ∈ Icc lo hi, 1 / (4 * lam c) ≤ deriv (sigmaHat P.toCutoffParams c) x)
    (hα : -R ≤ -(kappaComb * sigmaHat P.toCutoffParams c hi))
    (hβ : -(kappaComb * sigmaHat P.toCutoffParams c lo) ≤ R) :
    ∫ x in lo..hi,
      |(Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re| *
        (kappaComb * deriv (sigmaHat P.toCutoffParams c) x) * |x - x₀| ≤
      C * ((4 * lam c / kappaComb) * (4 * (1 + R) ^ (1 / 2 : ℝ)) + (4 * lam c * s₀) * 4) :=
  window_first_moment_bound_gen hlo hC hR hs₀ hlam hx₀ hs₀b
    (UpperE7.continuous_Wtip P c d) h8 hσ hσ' hL hα hβ

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowMoments.window_first_moment_boundOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_first_moment_boundOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowMoments.window_first_moment_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_first_moment_bound

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowMoments
