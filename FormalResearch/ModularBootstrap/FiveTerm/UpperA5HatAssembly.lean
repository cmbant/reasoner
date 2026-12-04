module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatRemainder

/-! # A5 step (3.2b): assembly of the window decomposition

* `mker_add_main`: `M(v, τ) + main(v, τ) = g(v)` with `g(v) = √π (2^{2/3} v)^{-1/2}` for `v > 0`, `0` otherwise (`Mker`, `windowLaplaceMain` vanish for `v ≤ 0`).
* `remainder_identity`: the four error pieces of `remainder_integral` add up to `pw ĥX - pw C_pre c^{1/3} g + T`, `T = pw (C_pre c^{1/3} M - C^up_sub c^{-1/3} comp)`.
* `window_hat_assembly`: hence `∫_lo^hi (pw hX - pw C_pre c^{1/3} g + T)` is integrable and `O(c^{-4/3} log c)`.
Class: proved. -/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatAssembly

open UpperDesign OuterStrip FormalResearch.Special UpperA5WindowLaplace UpperA5WindowJ32 UpperA5HatRemainder

/-- The finite-part kernel `g(v) = √π (2^{2/3} v)^{-1/2}` (`v > 0`), `0` otherwise. -/
noncomputable def gfin (w : ℝ) : ℝ :=
  if 0 < w then √π * ((2 : ℝ) ^ (2 / 3 : ℝ) * w) ^ (-(1 / 2) : ℝ) else 0

theorem mker_nonpos {w τ : ℝ} (hw : w ≤ 0) : Mker w τ = 0 := by
  unfold Mker
  have : w ^ (-(1 / 2) : ℝ) = 0 := by
    rcases hw.lt_or_eq with h | h
    · rw [Real.rpow_def_of_neg h]
      have : Real.cos (-(1 / 2 : ℝ) * π) = 0 := by
        rw [show -(1 / 2 : ℝ) * π = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
      rw [this, mul_zero]
    · rw [h]; exact Real.zero_rpow (by norm_num)
  rw [this]; ring

theorem mker_add_main (w τ : ℝ) : Mker w τ + windowLaplaceMain w τ = gfin w := by
  by_cases hw : 0 < w
  · unfold Mker windowLaplaceMain gfin
    simp only [hw, ite_true]
    have hβ : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ (-(1 / 2) : ℝ) = (2 : ℝ) ^ (-(1 / 3) : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    rw [Real.mul_rpow (by positivity) hw.le, hβ]
    ring
  · have hw' := not_lt.mp hw
    simp only [windowLaplaceMain, gfin, hw, ite_false, mker_nonpos hw', add_zero]

/-- Abstract pointwise remainder assembly for any chart value `v` (`cts:upper-vac`,
`ctu:upper-transfer`). -/
theorem remainder_identity_gen {c : ℝ} (v : ℝ) (x : ℝ) (pw Cpre Cs Aa τ hX Et : ℝ → ℝ)
    (hEt : Et x = hX x - Cpre x * c ^ (1 / 3 : ℝ) * Ihalf (-v) (τ x) -
        Cs x * c ^ (-(1 / 3) : ℝ) * J32 v (τ x) -
        Aa x * (airyAi (-v) * airyAi' (-v)) * (if 1 ≤ v then 1 else 0)) :
    pw x * Cpre x * c ^ (1 / 3 : ℝ) * (Ihalf (-v) (τ x) - windowLaplaceMain v (τ x)) +
        pw x * (Cs x * c ^ (-(1 / 3) : ℝ) * (J32 v (τ x) - windowJ32Main v (τ x))) +
        pw x * (Aa x * (airyAi (-v) * airyAi' (-v)) * (if 1 ≤ v then 1 else 0)) +
        pw x * Et x =
      pw x * hX x - pw x * Cpre x * c ^ (1 / 3 : ℝ) * gfin v +
        pw x * (Cpre x * c ^ (1 / 3 : ℝ) * Mker v (τ x) -
          Cs x * c ^ (-(1 / 3) : ℝ) * windowJ32Main v (τ x)) := by
  rw [hEt, ← mker_add_main v (τ x)]
  ring

/-- General-weight pointwise remainder assembly over `D : OuterTipDatum`
(`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem remainder_identityOf (D : OuterTipDatum) {c : ℝ} (P : CutoffParams) (x : ℝ) (pw Cpre Cs Aa τ hX Et : ℝ → ℝ)
    (hEt : Et x = hX x - Cpre x * c ^ (1 / 3 : ℝ) * Ihalf (-(kappaComb * UpperE1.sigmaHatOf D P c x)) (τ x) -
        Cs x * c ^ (-(1 / 3) : ℝ) * J32 (kappaComb * UpperE1.sigmaHatOf D P c x) (τ x) -
        Aa x * (airyAi (-(kappaComb * UpperE1.sigmaHatOf D P c x)) * airyAi' (-(kappaComb * UpperE1.sigmaHatOf D P c x))) *
          (if 1 ≤ kappaComb * UpperE1.sigmaHatOf D P c x then 1 else 0)) :
    pw x * Cpre x * c ^ (1 / 3 : ℝ) * (Ihalf (-(kappaComb * UpperE1.sigmaHatOf D P c x)) (τ x) -
          windowLaplaceMain (kappaComb * UpperE1.sigmaHatOf D P c x) (τ x)) +
        pw x * (Cs x * c ^ (-(1 / 3) : ℝ) * (J32 (kappaComb * UpperE1.sigmaHatOf D P c x) (τ x) -
          windowJ32Main (kappaComb * UpperE1.sigmaHatOf D P c x) (τ x))) +
        pw x * (Aa x * (airyAi (-(kappaComb * UpperE1.sigmaHatOf D P c x)) * airyAi' (-(kappaComb * UpperE1.sigmaHatOf D P c x))) *
          (if 1 ≤ kappaComb * UpperE1.sigmaHatOf D P c x then 1 else 0)) +
        pw x * Et x =
      pw x * hX x - pw x * Cpre x * c ^ (1 / 3 : ℝ) * gfin (kappaComb * UpperE1.sigmaHatOf D P c x) +
        pw x * (Cpre x * c ^ (1 / 3 : ℝ) * Mker (kappaComb * UpperE1.sigmaHatOf D P c x) (τ x) -
          Cs x * c ^ (-(1 / 3) : ℝ) * windowJ32Main (kappaComb * UpperE1.sigmaHatOf D P c x) (τ x)) :=
  remainder_identity_gen (kappaComb * UpperE1.sigmaHatOf D P c x) x pw Cpre Cs Aa τ hX Et hEt

theorem remainder_identity {c : ℝ} (P : CutoffParams) (x : ℝ) (pw Cpre Cs Aa τ hX Et : ℝ → ℝ)
    (hEt : Et x = hX x - Cpre x * c ^ (1 / 3 : ℝ) * Ihalf (-(kappaComb * sigmaHat P c x)) (τ x) -
        Cs x * c ^ (-(1 / 3) : ℝ) * J32 (kappaComb * sigmaHat P c x) (τ x) -
        Aa x * (airyAi (-(kappaComb * sigmaHat P c x)) * airyAi' (-(kappaComb * sigmaHat P c x))) *
          (if 1 ≤ kappaComb * sigmaHat P c x then 1 else 0)) :
    pw x * Cpre x * c ^ (1 / 3 : ℝ) * (Ihalf (-(kappaComb * sigmaHat P c x)) (τ x) -
          windowLaplaceMain (kappaComb * sigmaHat P c x) (τ x)) +
        pw x * (Cs x * c ^ (-(1 / 3) : ℝ) * (J32 (kappaComb * sigmaHat P c x) (τ x) -
          windowJ32Main (kappaComb * sigmaHat P c x) (τ x))) +
        pw x * (Aa x * (airyAi (-(kappaComb * sigmaHat P c x)) * airyAi' (-(kappaComb * sigmaHat P c x))) *
          (if 1 ≤ kappaComb * sigmaHat P c x then 1 else 0)) +
        pw x * Et x =
      pw x * hX x - pw x * Cpre x * c ^ (1 / 3 : ℝ) * gfin (kappaComb * sigmaHat P c x) +
        pw x * (Cpre x * c ^ (1 / 3 : ℝ) * Mker (kappaComb * sigmaHat P c x) (τ x) -
          Cs x * c ^ (-(1 / 3) : ℝ) * windowJ32Main (kappaComb * sigmaHat P c x) (τ x)) :=
  remainder_identity_gen (kappaComb * sigmaHat P c x) x pw Cpre Cs Aa τ hX Et hEt


/-- Transport of integrability and of an integral bound along a pointwise identity on `[lo, hi]`. -/
theorem assembly_of_remainder {lo hi ε : ℝ} (hlh : lo ≤ hi) {R R' : ℝ → ℝ}
    (hR : IntervalIntegrable R volume lo hi ∧ |∫ x in lo..hi, R x| ≤ ε) (heq : ∀ x ∈ Icc lo hi, R x = R' x) :
    IntervalIntegrable R' volume lo hi ∧ |∫ x in lo..hi, R' x| ≤ ε := by
  refine ⟨hR.1.congr (fun x hx => ?_), ?_⟩
  · rw [uIoc_of_le hlh] at hx
    exact heq x ⟨hx.1.le, hx.2⟩
  · have : ∫ x in lo..hi, R' x = ∫ x in lo..hi, R x :=
      intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le hlh] at hx; exact (heq x hx).symm
    rw [this]; exact hR.2

theorem mker_le {w τ : ℝ} (hw : 0 < w) (hτ : 0 < τ) :
    |Mker w τ| ≤ √π * (2 : ℝ) ^ (2 / 3 : ℝ) * τ * Real.sqrt w := by
  unfold Mker
  set β : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) with hβ
  have hβ0 : 0 < β := by positivity
  have h1 : 0 ≤ 1 - Real.exp (-(β * τ * w)) := by
    have : Real.exp (-(β * τ * w)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : 0 ≤ β * τ * w := by positivity
      linarith only [this]
    linarith only [this]
  have h2 : 1 - Real.exp (-(β * τ * w)) ≤ β * τ * w := by
    have := Real.add_one_le_exp (-(β * τ * w))
    linarith only [this]
  have h3 : (2 : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have h4 : w ^ (-(1 / 2) : ℝ) * w = Real.sqrt w := by
    nth_rw 2 [← Real.rpow_one w]
    rw [← Real.rpow_add hw, Real.sqrt_eq_rpow]; norm_num
  have h5 : 0 ≤ w ^ (-(1 / 2) : ℝ) := by positivity
  have h6 : (2 : ℝ) ^ (-(1 / 3) : ℝ) * √π * w ^ (-(1 / 2) : ℝ) * (1 - Real.exp (-(β * τ * w))) ≤
      1 * √π * w ^ (-(1 / 2) : ℝ) * (β * τ * w) := by gcongr
  rw [abs_of_nonneg (by positivity)]
  calc _ ≤ 1 * √π * w ^ (-(1 / 2) : ℝ) * (β * τ * w) := h6
    _ = √π * β * τ * (w ^ (-(1 / 2) : ℝ) * w) := by ring
    _ = _ := by rw [h4]

theorem comp_le {w τ : ℝ} (hτ : 0 ≤ τ) :
    |windowJ32Main w τ| ≤ Real.sqrt ((2 : ℝ) ^ (2 / 3 : ℝ) * max w 0) := by
  unfold windowJ32Main
  split_ifs with hp
  · rw [abs_of_nonneg (by positivity), ← Real.sqrt_eq_rpow, max_eq_left hp.le]
    have : Real.exp (-((2 : ℝ) ^ (2 / 3 : ℝ) * τ * w)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : 0 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * τ * w := by positivity
      linarith only [this]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) this
  · rw [abs_zero]; exact Real.sqrt_nonneg _

theorem v_lower {lo hi m0 : ℝ} {v v' : ℝ → ℝ} (hvd : ∀ x ∈ Icc lo hi, HasDerivAt v (v' x) x)
    (hvmin : ∀ x ∈ Icc lo hi, m0 ≤ v' x) {x0 : ℝ} (hx0 : x0 ∈ Icc lo hi) (hvx0 : v x0 = 0) :
    ∀ x ∈ Icc x0 hi, m0 * (x - x0) ≤ v x := by
  have hvcont : ContinuousOn v (Icc lo hi) := fun x hx => (hvd x hx).continuousAt.continuousWithinAt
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

/-- The `[lo, x_T]` part of `T`: `T = 0` where `v ≤ 0`, and `|T| ≲ c^{-2/3} log c` where `0 < v ≤ V_1`; the `x`-length of `{0 < v ≤ V_1}` is `≲ c^{-2/3}`. -/
theorem T_small {Apw KC Cs0 Tm V1 μ : ℝ} (hApw : 0 ≤ Apw) (hKC : 0 ≤ KC) (hCs0 : 0 ≤ Cs0) (hTm : 0 ≤ Tm) (hV1 : 0 ≤ V1)
    (hμ : 0 < μ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {c lo xT : ℝ}, 3 ≤ c → lo ≤ xT → ∀ (v v' pw Cpre Cs τ : ℝ → ℝ),
      (∀ x ∈ Icc lo xT, HasDerivAt v (v' x) x) →
      (∀ x ∈ Icc lo xT, 1 ≤ μ * c ^ (-(2 / 3) : ℝ) * v' x) →
      v lo ≤ 0 → 0 ≤ v xT → v xT ≤ V1 →
      (∀ x ∈ Icc lo xT, |pw x| ≤ Apw * c ^ (-(1 / 3) : ℝ)) → (∀ x ∈ Icc lo xT, |Cpre x| ≤ KC) →
      (∀ x ∈ Icc lo xT, |Cs x| ≤ Cs0) → (∀ x ∈ Icc lo xT, 0 < τ x ∧ τ x ≤ Tm * (c ^ (-(2 / 3) : ℝ) * Real.log c)) →
      |∫ x in lo..xT, pw x * (Cpre x * c ^ (1 / 3 : ℝ) * Mker (v x) (τ x) -
          Cs x * c ^ (-(1 / 3) : ℝ) * windowJ32Main (v x) (τ x))| ≤ K * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
  set β : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) with hβ
  have hβ0 : 0 < β := by positivity
  set BT : ℝ := Apw * (KC * (√π * β * Tm * Real.sqrt V1) + Cs0 * Real.sqrt (β * V1)) with hBT
  have hBT0 : 0 ≤ BT := by positivity
  refine ⟨BT * V1 * μ, by positivity, ?_⟩
  intro c lo xT hc hlx v v' pw Cpre Cs τ hvd hvm hva hvb hvV hpw hCp hCs hτ
  have hc0 : 0 < c := by linarith only [hc]
  have hc1 : 1 ≤ c := by linarith only [hc]
  have hℓ := UpperA5GxErr.log_ge_one hc
  set L : ℝ := c ^ (-(1 / 3) : ℝ) with hLdef
  have hL : 0 < L := Real.rpow_pos_of_pos hc0 _
  have hL2 : c ^ (-(2 / 3) : ℝ) = L ^ 2 := by
    rw [hLdef, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hL4 : c ^ (-(4 / 3) : ℝ) = L ^ 4 := by
    rw [hLdef, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hLc : L * c ^ (1 / 3 : ℝ) = 1 := by
    rw [hLdef, ← Real.rpow_add hc0]; norm_num
  have hc13 : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  rw [hL2] at hvm hτ
  rw [hL4]
  have hμL : 0 < μ * L ^ 2 := by positivity
  set m0 : ℝ := 1 / (μ * L ^ 2) with hm0def
  have hm0 : 0 < m0 := by positivity
  have hvmin : ∀ x ∈ Icc lo xT, m0 ≤ v' x := by
    intro x hx
    rw [hm0def, div_le_iff₀ hμL]
    have := hvm x hx
    linarith only [this]
  obtain ⟨x0, hx0, hvx0, -⟩ := chart_x0 hlx hm0 hvd hvmin hva hvb
  have hsm := UpperA5HatDom.chart_mono (lo := lo) (hi := xT) hm0 hvd hvmin
  have hlow := v_lower hvd hvmin hx0 hvx0
  have hlen : xT - x0 ≤ V1 * μ * L ^ 2 := by
    have h1 := hlow xT ⟨hx0.2, le_rfl⟩
    have h2 : m0 * (xT - x0) ≤ V1 := h1.trans hvV
    rw [hm0def, one_div, ← div_eq_inv_mul, div_le_iff₀ hμL] at h2
    linarith only [h2]
  -- pointwise bound
  set T : ℝ → ℝ := fun x => pw x * (Cpre x * c ^ (1 / 3 : ℝ) * Mker (v x) (τ x) -
          Cs x * c ^ (-(1 / 3) : ℝ) * windowJ32Main (v x) (τ x)) with hTdef
  have hT0 : ∀ x ∈ Icc lo xT, v x ≤ 0 → T x = 0 := by
    intro x hx hv
    simp only [hTdef, mker_nonpos hv, windowJ32Main, not_lt.mpr hv, ite_false]
    ring
  have hTb : ∀ x ∈ Icc x0 xT, |T x| ≤ BT * L ^ 2 * Real.log c := by
    intro x hx
    have hxI : x ∈ Icc lo xT := ⟨hx0.1.trans hx.1, hx.2⟩
    by_cases hv : v x ≤ 0
    · rw [hT0 x hxI hv, abs_zero]; positivity
    · have hvp : 0 < v x := not_le.mp hv
      have hvle : v x ≤ V1 := by
        have := hsm.monotoneOn hxI ⟨hlx, le_rfl⟩ hx.2
        linarith only [this, hvV]
      obtain ⟨hτ0, hτ1⟩ := hτ x hxI
      have hMk := mker_le hvp hτ0
      have hcp := comp_le (w := v x) hτ0.le
      rw [max_eq_left hvp.le] at hcp
      have hsq : Real.sqrt (v x) ≤ Real.sqrt V1 := Real.sqrt_le_sqrt hvle
      have hsq2 : Real.sqrt (β * v x) ≤ Real.sqrt (β * V1) := Real.sqrt_le_sqrt (by nlinarith only [hvle, hβ0])
      have hM1 : |Mker (v x) (τ x)| ≤ √π * β * (Tm * (L ^ 2 * Real.log c)) * Real.sqrt V1 :=
        hMk.trans (mul_le_mul (mul_le_mul_of_nonneg_left hτ1 (by positivity)) hsq (Real.sqrt_nonneg _) (by positivity))
      simp only [hTdef]
      rw [abs_mul]
      have hpwx := hpw x hxI
      have e1 : |Cpre x * c ^ (1 / 3 : ℝ) * Mker (v x) (τ x) - Cs x * c ^ (-(1 / 3) : ℝ) * windowJ32Main (v x) (τ x)| ≤
          KC * c ^ (1 / 3 : ℝ) * (√π * β * (Tm * (L ^ 2 * Real.log c)) * Real.sqrt V1) +
            Cs0 * L * Real.sqrt (β * V1) := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_of_pos hc13]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (hCp x hxI) hc13.le) hM1 (abs_nonneg _) (by positivity)
        · rw [abs_mul, abs_mul, abs_of_pos hL]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (hCs x hxI) hL.le) (hcp.trans hsq2) (abs_nonneg _) (by positivity)
      refine (mul_le_mul hpwx e1 (abs_nonneg _) (by positivity)).trans ?_
      have e : Apw * L * (KC * c ^ (1 / 3 : ℝ) * (√π * β * (Tm * (L ^ 2 * Real.log c)) * Real.sqrt V1) +
          Cs0 * L * Real.sqrt (β * V1)) =
          Apw * KC * √π * β * Tm * Real.sqrt V1 * (L * c ^ (1 / 3 : ℝ)) * (L ^ 2 * Real.log c) +
            Apw * Cs0 * Real.sqrt (β * V1) * L ^ 2 := by ring
      rw [e, hLc]
      have hB0 : 0 ≤ Apw * Cs0 * Real.sqrt (β * V1) := by positivity
      have h1 : Apw * Cs0 * Real.sqrt (β * V1) * L ^ 2 ≤ Apw * Cs0 * Real.sqrt (β * V1) * (L ^ 2 * Real.log c) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hℓ) hB0
      have e2 : BT * L ^ 2 * Real.log c = Apw * KC * √π * β * Tm * Real.sqrt V1 * (L ^ 2 * Real.log c) +
          Apw * Cs0 * Real.sqrt (β * V1) * (L ^ 2 * Real.log c) := by rw [hBT]; ring
      have e3 : Apw * KC * √π * β * Tm * Real.sqrt V1 * 1 * (L ^ 2 * Real.log c) =
          Apw * KC * √π * β * Tm * Real.sqrt V1 * (L ^ 2 * Real.log c) := by ring
      rw [e3, e2]
      exact add_le_add_right h1 _
  have hKn : 0 ≤ BT * L ^ 2 * Real.log c := by positivity
  rw [← Real.norm_eq_abs]
  by_cases hint : IntervalIntegrable T volume lo xT
  swap
  · rw [intervalIntegral.integral_undef hint, norm_zero]; positivity
  have hint1 := hint.mono_set (by rw [uIcc_of_le hx0.1, uIcc_of_le hlx]; exact Icc_subset_Icc le_rfl hx0.2)
  have hint2 := hint.mono_set (by rw [uIcc_of_le hx0.2, uIcc_of_le hlx]; exact Icc_subset_Icc hx0.1 le_rfl)
  rw [← integral_add_adjacent_intervals hint1 hint2]
  have hz : ∫ x in lo..x0, T x = 0 := by
    have : ∫ x in lo..x0, T x = ∫ x in lo..x0, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hx0.1] at hx
      have hxI : x ∈ Icc lo xT := ⟨hx.1, hx.2.trans hx0.2⟩
      refine hT0 x hxI ?_
      have := hsm.monotoneOn hxI hx0 hx.2
      linarith only [this, hvx0]
    rw [this]; simp
  rw [hz, zero_add]
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := x0) (b := xT) (f := T)
    (C := BT * L ^ 2 * Real.log c) (fun x hx => by
      rw [uIoc_of_le hx0.2] at hx
      exact (Real.norm_eq_abs _ ▸ hTb x ⟨hx.1.le, hx.2⟩))
  refine h2.trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hx0.2)]
  calc BT * L ^ 2 * Real.log c * (xT - x0) ≤ BT * L ^ 2 * Real.log c * (V1 * μ * L ^ 2) :=
        mul_le_mul_of_nonneg_left hlen hKn
    _ = BT * V1 * μ * (L ^ 4 * Real.log c) := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatAssembly.mker_add_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mker_add_main

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatAssembly.remainder_identityOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms remainder_identityOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatAssembly.remainder_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms remainder_identity

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatAssembly.T_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms T_small

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatAssembly.assembly_of_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms assembly_of_remainder

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatAssembly
