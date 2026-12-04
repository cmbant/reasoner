module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatCalc
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatDom
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxErr

/-! # A5 step (3.2b): the `J_{3/2}` comparator error integrates to `O(c^{-4/3} log c)`

`∫ pw C^up_sub c^{-1/3} (J32 - windowJ32Main) dx`: the pointwise clauses (`E4b`: `|J32 - main| <= C/v` for `v >= 1`, bounded for `|v| <= 4`; `E4bLobe`:
exponential decay for `v <= -1`) give the dominator `K_0 / max(v, 1) + C e^{-|v|/C}`, whose integral is `O(log v_hi) = O(log c)`; the prefactor `pw C^up_sub c^{-1/3}`
times `dx/dv <= 4λ/κ` is `O(c^{-4/3})`.  Class: proved. -/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatJ32

open UpperA5HatCalc UpperA5HatDom

/-- `w ↦ 1 / max(w, 1)`. -/
noncomputable def invC (w : ℝ) : ℝ := (max w 1)⁻¹

theorem invC_continuous : Continuous invC := by
  unfold invC
  refine (continuous_id.max continuous_const).inv₀ fun v => ?_
  exact (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'

theorem invC_nonneg (w : ℝ) : 0 ≤ invC w := by
  unfold invC; exact inv_nonneg.mpr (le_trans zero_le_one (le_max_right _ _))

theorem invC_le_one (w : ℝ) : invC w ≤ 1 := by
  unfold invC; exact inv_le_one_of_one_le₀ (le_max_right _ _)

theorem int_invC_neg1 {q : ℝ} (hq : 1 ≤ q) : ∫ w in (-1)..q, invC w ≤ 2 + Real.log q := by
  have hc := invC_continuous
  rw [← integral_add_adjacent_intervals (b := 1) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ w in (-1 : ℝ)..1, invC w ≤ ∫ w in (-1 : ℝ)..1, (1 : ℝ) :=
    integral_mono_on (by norm_num) (hc.intervalIntegrable _ _) (by simp) fun w _ => invC_le_one w
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
  norm_num at h1
  have h2 : ∫ w in (1 : ℝ)..q, invC w = Real.log q := by
    have hd : ∀ w ∈ uIcc (1 : ℝ) q, HasDerivAt Real.log (invC w) w := by
      intro w hw
      rw [uIcc_of_le hq] at hw
      have hw0 : 0 < w := by linarith only [hw.1]
      have := Real.hasDerivAt_log hw0.ne'
      refine this.congr_deriv ?_
      unfold invC; rw [max_eq_left hw.1]
    rw [integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    simp
  linarith only [h1, h2]

theorem log_le_chart {c L V' b : ℝ} (hc : 3 ≤ c) (hL : L = c ^ (-(1 / 3) : ℝ)) (hb1 : 1 ≤ b) (hb : b ≤ V' / L ^ 2) :
    Real.log b ≤ (V' + 1) * Real.log c := by
  have hc0 : 0 < c := by linarith only [hc]
  have hℓ := UpperA5GxErr.log_ge_one hc
  have hL0 : 0 < L := by rw [hL]; exact Real.rpow_pos_of_pos hc0 _
  have hV'0 : 0 < V' := by
    have : 0 < V' / L ^ 2 := lt_of_lt_of_le (by linarith only [hb1]) hb
    rwa [div_pos_iff_of_pos_right (by positivity)] at this
  have h1 : Real.log b ≤ Real.log (V' / L ^ 2) := Real.log_le_log (by linarith only [hb1]) hb
  have h2 : Real.log (V' / L ^ 2) = Real.log V' - 2 * Real.log L := by
    rw [Real.log_div hV'0.ne' (by positivity), Real.log_pow]; push_cast; ring
  have h3 : Real.log L = -(1 / 3) * Real.log c := by rw [hL, Real.log_rpow hc0]
  have h4 : Real.log V' ≤ V' - 1 := Real.log_le_sub_one_of_pos hV'0
  nlinarith only [h1, h2, h3, h4, hℓ, hV'0]

open UpperDesign OuterStrip in
/-- **The `J_{3/2}` comparator error integrates to `O(c^{-4/3} log c)`** for any chart function
`σ : ℝ → ℝ` (`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem j32_integral_gen (σ : ℝ → ℝ) {c lo hi : ℝ} (hc : 3 ≤ c) (hlh : lo ≤ hi) (pw Cs g : ℝ → ℝ)
    {Cl Cj K4 Apw Cs0 Vb : ℝ} (hCl : 0 < Cl) (hCj : 0 ≤ Cj) (hK4 : 0 ≤ K4) (hApw : 0 ≤ Apw) (hCs0 : 0 ≤ Cs0)
    (hVb : 0 ≤ Vb)
    (hσ : ∀ x ∈ Icc lo hi, HasDerivAt σ (deriv σ x) x)
    (hσm : ∀ x ∈ Icc lo hi, 1 / (4 * lam c) ≤ deriv σ x)
    (hσc : ContinuousOn (deriv σ) (Icc lo hi))
    (hva : kappaComb * σ lo ≤ -1)
    (hvb : 1 ≤ kappaComb * σ hi) (hvbV : kappaComb * σ hi ≤ Vb / lam c)
    (hpw : ∀ x ∈ Icc lo hi, |pw x| ≤ Apw * c ^ (-(1 / 3) : ℝ))
    (hCs : ∀ x ∈ Icc lo hi, |Cs x| ≤ Cs0)
    (hg1 : ∀ x ∈ Icc lo hi, 1 ≤ kappaComb * σ x → |g x| ≤ Cj / (kappaComb * σ x))
    (hg2 : ∀ x ∈ Icc lo hi, |kappaComb * σ x| ≤ 4 → |g x| ≤ K4)
    (hg3 : ∀ x ∈ Icc lo hi, kappaComb * σ x ≤ -1 →
      |g x| ≤ Cl * Real.exp (-(|kappaComb * σ x| ^ (3 / 2 : ℝ) / Cl))) :
    |∫ x in lo..hi, pw x * (Cs x * c ^ (-(1 / 3) : ℝ) * g x)| ≤
      (4 * Apw * Cs0 * kTip ^ (-(2 / 3) : ℝ) / kappaComb) *
        (Cl * Cl + 2 * (Cj + K4) + (Cj + K4) * (Vb / kTip ^ (-(2 / 3) : ℝ) + 1)) *
        (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
  have hc0 : 0 < c := by linarith only [hc]
  have hc1 : 1 ≤ c := by linarith only [hc]
  have hℓ := UpperA5GxErr.log_ge_one hc
  have hκ := kappaComb_pos
  have hla := UpperE7.lam_pos' hc0
  have hk := kTip_pos
  set L : ℝ := c ^ (-(1 / 3) : ℝ) with hLdef
  have hL : 0 < L := Real.rpow_pos_of_pos hc0 _
  have hL4 : c ^ (-(4 / 3) : ℝ) = L ^ 4 := by
    rw [hLdef, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hL2 : c ^ (-(2 / 3) : ℝ) = L ^ 2 := by
    rw [hLdef, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  set ℓ : ℝ := Real.log c with hℓdef
  set k0 : ℝ := kTip ^ (-(2 / 3) : ℝ) with hk0def
  have hk0 : 0 < k0 := Real.rpow_pos_of_pos hk _
  have hlam : lam c = k0 * L ^ 2 := by rw [UpperE1.lam_eq hc0, hL2]
  set m : ℝ := kappaComb / (4 * lam c) with hmdef
  have hm : 0 < m := by positivity
  set Ab : ℝ := Apw * Cs0 * L ^ 2 / m with hAbdef
  have hAb : 0 ≤ Ab := by positivity
  set K0 : ℝ := Cj + K4 with hK0def
  have hK0 : 0 ≤ K0 := by positivity
  set v : ℝ → ℝ := fun x => kappaComb * σ x with hvdef
  set v' : ℝ → ℝ := fun x => kappaComb * deriv σ x with hv'def
  have hvd : ∀ x ∈ Icc lo hi, HasDerivAt v (v' x) x := fun x hx => (hσ x hx).const_mul kappaComb
  have hv'c : ContinuousOn v' (Icc lo hi) := continuousOn_const.mul hσc
  have hvm : ∀ x ∈ Icc lo hi, m ≤ v' x := by
    intro x hx
    have e : m = kappaComb * (1 / (4 * lam c)) := by rw [hmdef]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (hσm x hx) hκ.le
  have hpt : ∀ x ∈ Icc lo hi, ∀ Gv : ℝ, 0 ≤ Gv → |g x| ≤ Gv →
      ‖pw x * (Cs x * L * g x)‖ ≤ (Ab * Gv) * v' x := by
    intro x hx Gv hG hgG
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hL]
    have h1 : |pw x| * (|Cs x| * L * |g x|) ≤ (Apw * L) * (Cs0 * L * Gv) :=
      mul_le_mul (hpw x hx) (mul_le_mul (mul_le_mul_of_nonneg_right (hCs x hx) hL.le) hgG (abs_nonneg _)
        (by positivity)) (by positivity) (by positivity)
    have h2 : Ab * m = Apw * Cs0 * L ^ 2 := by rw [hAbdef]; field_simp
    have h3 : (Ab * Gv) * m ≤ (Ab * Gv) * v' x := mul_le_mul_of_nonneg_left (hvm x hx) (by positivity)
    have h4 : (Ab * Gv) * m = (Apw * L) * (Cs0 * L * Gv) := by
      have : (Ab * Gv) * m = (Ab * m) * Gv := by ring
      rw [this, h2]; ring
    linarith only [h1, h3, h4]
  have hlob0 : ∀ w, 0 ≤ Ab * (Cl * lobeC Cl w) := fun w => by
    have := lobeC_nonneg Cl w; positivity
  have hr0 : ∀ w, 0 ≤ Ab * (K0 * invC w) := fun w => by
    have := invC_nonneg w; positivity
  have hseg := seg_integral (lo := lo) (hi := hi) hlh (v := v) (v' := v') hm hvd hv'c hvm hva (by linarith only [hvb])
    (Bl := fun w => Ab * (Cl * lobeC Cl w)) (Br := fun w => Ab * (K0 * invC w))
    (continuous_const.mul (continuous_const.mul (lobeC_continuous Cl)))
    (continuous_const.mul (continuous_const.mul invC_continuous)) hlob0 hr0
    (fun x => pw x * (Cs x * L * g x))
    (fun x hx hv => by
      refine hpt x hx _ (by have := lobeC_nonneg Cl (v x); positivity) ?_
      have h := hg3 x hx hv
      have hv1 : 1 ≤ |v x| := by rw [abs_of_nonpos (by linarith only [hv])]; linarith only [hv]
      have h1 : |v x| ≤ |v x| ^ (3 / 2 : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le hv1 (show (1 : ℝ) ≤ 3 / 2 by norm_num)
        simpa using this
      have h2 : Real.exp (-(|v x| ^ (3 / 2 : ℝ) / Cl)) ≤ lobeC Cl (v x) := by
        unfold lobeC
        apply Real.exp_le_exp.mpr
        have := div_le_div_of_nonneg_right h1 hCl.le
        linarith only [this]
      exact h.trans (mul_le_mul_of_nonneg_left h2 hCl.le))
    (fun x hx hv => by
      refine hpt x hx _ (by have := invC_nonneg (v x); positivity) ?_
      rcases le_total 1 (v x) with h | h
      · have := hg1 x hx h
        have e : invC (v x) = (v x)⁻¹ := by unfold invC; rw [max_eq_left h]
        rw [e]
        calc |g x| ≤ Cj / v x := this
          _ = Cj * (v x)⁻¹ := by ring
          _ ≤ K0 * (v x)⁻¹ := mul_le_mul_of_nonneg_right (by linarith only [hK4]) (by positivity)
      · have := hg2 x hx (by rw [abs_le]; constructor <;> linarith only [hv, h])
        have e : invC (v x) = 1 := by unfold invC; rw [max_eq_right h]; simp
        rw [e]
        linarith only [this, hCj])
  have hI1 : ∫ w in (v lo)..(-1), Ab * (Cl * lobeC Cl w) = Ab * Cl * ∫ w in (v lo)..(-1), lobeC Cl w := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
  have hI2 : ∫ w in (-1)..(v hi), Ab * (K0 * invC w) = Ab * K0 * ∫ w in (-1)..(v hi), invC w := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
  rw [hI1, hI2] at hseg
  have j1 := int_lobe_left (C := Cl) hCl hva
  have j2 := int_invC_neg1 hvb
  have hV' : Vb / lam c = (Vb / k0) / L ^ 2 := by rw [hlam]; field_simp
  have j3 := log_le_chart hc hLdef hvb (V' := Vb / k0) (by rw [← hV']; exact hvbV)
  rw [hL4, ← Real.norm_eq_abs]
  refine hseg.trans ?_
  have hq0 : 0 ≤ Cl * Cl + 2 * K0 + K0 * (Vb / k0 + 1) := by positivity
  have e1 : Ab * Cl * ∫ w in (v lo)..(-1), lobeC Cl w ≤ Ab * Cl * Cl :=
    mul_le_mul_of_nonneg_left j1 (by positivity)
  have e2 : Ab * K0 * ∫ w in (-1)..(v hi), invC w ≤ Ab * K0 * (2 + (Vb / k0 + 1) * ℓ) :=
    mul_le_mul_of_nonneg_left (j2.trans (by linarith only [j3])) (by positivity)
  have e3 : Ab * Cl * Cl + Ab * K0 * (2 + (Vb / k0 + 1) * ℓ) ≤
      Ab * (Cl * Cl + 2 * K0 + K0 * (Vb / k0 + 1)) * ℓ := by
    have : Ab * (Cl * Cl + 2 * K0 + K0 * (Vb / k0 + 1)) * ℓ =
        Ab * Cl * Cl * ℓ + Ab * K0 * (2 * ℓ) + Ab * K0 * ((Vb / k0 + 1) * ℓ) := by ring
    rw [this]
    have h1 : Ab * Cl * Cl ≤ Ab * Cl * Cl * ℓ := by
      have : 0 ≤ Ab * Cl * Cl := by positivity
      nlinarith only [this, hℓ]
    have h2 : Ab * K0 * 2 ≤ Ab * K0 * (2 * ℓ) := by
      have : 0 ≤ Ab * K0 := by positivity
      nlinarith only [this, hℓ]
    nlinarith only [h1, h2]
  refine (add_le_add e1 e2).trans (e3.trans (le_of_eq ?_))
  rw [hAbdef, hmdef, hlam]
  field_simp

open UpperDesign OuterStrip in
/-- **General-weight `J_{3/2}` comparator error integrates to `O(c^{-4/3} log c)`** over
`D : OuterTipDatum` (`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem j32_integralOf (D : OuterTipDatum) (P : CutoffParams) {c lo hi : ℝ} (hc : 3 ≤ c) (hlh : lo ≤ hi) (pw Cs g : ℝ → ℝ)
    {Cl Cj K4 Apw Cs0 Vb : ℝ} (hCl : 0 < Cl) (hCj : 0 ≤ Cj) (hK4 : 0 ≤ K4) (hApw : 0 ≤ Apw) (hCs0 : 0 ≤ Cs0)
    (hVb : 0 ≤ Vb)
    (hσ : ∀ x ∈ Icc lo hi, HasDerivAt (UpperE1.sigmaHatOf D P c) (deriv (UpperE1.sigmaHatOf D P c) x) x)
    (hσm : ∀ x ∈ Icc lo hi, 1 / (4 * lam c) ≤ deriv (UpperE1.sigmaHatOf D P c) x)
    (hσc : ContinuousOn (deriv (UpperE1.sigmaHatOf D P c)) (Icc lo hi))
    (hva : kappaComb * UpperE1.sigmaHatOf D P c lo ≤ -1)
    (hvb : 1 ≤ kappaComb * UpperE1.sigmaHatOf D P c hi) (hvbV : kappaComb * UpperE1.sigmaHatOf D P c hi ≤ Vb / lam c)
    (hpw : ∀ x ∈ Icc lo hi, |pw x| ≤ Apw * c ^ (-(1 / 3) : ℝ))
    (hCs : ∀ x ∈ Icc lo hi, |Cs x| ≤ Cs0)
    (hg1 : ∀ x ∈ Icc lo hi, 1 ≤ kappaComb * UpperE1.sigmaHatOf D P c x → |g x| ≤ Cj / (kappaComb * UpperE1.sigmaHatOf D P c x))
    (hg2 : ∀ x ∈ Icc lo hi, |kappaComb * UpperE1.sigmaHatOf D P c x| ≤ 4 → |g x| ≤ K4)
    (hg3 : ∀ x ∈ Icc lo hi, kappaComb * UpperE1.sigmaHatOf D P c x ≤ -1 →
      |g x| ≤ Cl * Real.exp (-(|kappaComb * UpperE1.sigmaHatOf D P c x| ^ (3 / 2 : ℝ) / Cl))) :
    |∫ x in lo..hi, pw x * (Cs x * c ^ (-(1 / 3) : ℝ) * g x)| ≤
      (4 * Apw * Cs0 * kTip ^ (-(2 / 3) : ℝ) / kappaComb) *
        (Cl * Cl + 2 * (Cj + K4) + (Cj + K4) * (Vb / kTip ^ (-(2 / 3) : ℝ) + 1)) *
        (c ^ (-(4 / 3) : ℝ) * Real.log c) :=
  j32_integral_gen (UpperE1.sigmaHatOf D P c) hc hlh pw Cs g hCl hCj hK4 hApw hCs0 hVb hσ hσm hσc hva hvb hvbV hpw hCs hg1 hg2 hg3

open UpperDesign in
/-- **The `J_{3/2}` comparator error integrates to `O(c^{-4/3} log c)`.** -/
theorem j32_integral (P : CutoffParams) {c lo hi : ℝ} (hc : 3 ≤ c) (hlh : lo ≤ hi) (pw Cs g : ℝ → ℝ)
    {Cl Cj K4 Apw Cs0 Vb : ℝ} (hCl : 0 < Cl) (hCj : 0 ≤ Cj) (hK4 : 0 ≤ K4) (hApw : 0 ≤ Apw) (hCs0 : 0 ≤ Cs0)
    (hVb : 0 ≤ Vb)
    (hσ : ∀ x ∈ Icc lo hi, HasDerivAt (sigmaHat P c) (deriv (sigmaHat P c) x) x)
    (hσm : ∀ x ∈ Icc lo hi, 1 / (4 * lam c) ≤ deriv (sigmaHat P c) x)
    (hσc : ContinuousOn (deriv (sigmaHat P c)) (Icc lo hi))
    (hva : kappaComb * sigmaHat P c lo ≤ -1)
    (hvb : 1 ≤ kappaComb * sigmaHat P c hi) (hvbV : kappaComb * sigmaHat P c hi ≤ Vb / lam c)
    (hpw : ∀ x ∈ Icc lo hi, |pw x| ≤ Apw * c ^ (-(1 / 3) : ℝ))
    (hCs : ∀ x ∈ Icc lo hi, |Cs x| ≤ Cs0)
    (hg1 : ∀ x ∈ Icc lo hi, 1 ≤ kappaComb * sigmaHat P c x → |g x| ≤ Cj / (kappaComb * sigmaHat P c x))
    (hg2 : ∀ x ∈ Icc lo hi, |kappaComb * sigmaHat P c x| ≤ 4 → |g x| ≤ K4)
    (hg3 : ∀ x ∈ Icc lo hi, kappaComb * sigmaHat P c x ≤ -1 →
      |g x| ≤ Cl * Real.exp (-(|kappaComb * sigmaHat P c x| ^ (3 / 2 : ℝ) / Cl))) :
    |∫ x in lo..hi, pw x * (Cs x * c ^ (-(1 / 3) : ℝ) * g x)| ≤
      (4 * Apw * Cs0 * kTip ^ (-(2 / 3) : ℝ) / kappaComb) *
        (Cl * Cl + 2 * (Cj + K4) + (Cj + K4) * (Vb / kTip ^ (-(2 / 3) : ℝ) + 1)) *
        (c ^ (-(4 / 3) : ℝ) * Real.log c) :=
  j32_integral_gen (sigmaHat P c) hc hlh pw Cs g hCl hCj hK4 hApw hCs0 hVb hσ hσm hσc hva hvb hvbV hpw hCs hg1 hg2 hg3

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatJ32.j32_integralOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms j32_integralOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatJ32.j32_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms j32_integral

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatJ32
