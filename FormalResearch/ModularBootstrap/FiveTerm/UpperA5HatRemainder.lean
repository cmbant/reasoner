module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatJ32Cont
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatEtilde
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatJ32
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatEodd

/-! # A5 step (3.2b): the remainder of the window decomposition integrates to `O(c^{-4/3} log c)`

`remainder_integral`: the four error pieces of `window_hat_decomp` (the `P` term `pw C_pre c^{1/3} (I_half - main)`, the `J_{3/2}` term, `E_odd`, `Ẽ`) are
interval integrable and their sum is `O(c^{-4/3} log c)`, from `pterm_integral`, `j32_integral`, `eodd_integral`, `etilde_integral`; the `J_{3/2}` size
inputs are taken from `E4b`, `E4bLobe`.  Class: proved. -/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatRemainder

open UpperDesign OuterStrip FormalResearch.Special UpperA5WindowLaplace UpperA5WindowJ32 UpperA5HatDvX UpperA5HatPtermInt UpperA5HatJ32Cont
  UpperA5HatEtilde UpperA5HatJ32 UpperA5HatEodd UpperA5HatDom UpperA5HatPterm

theorem chart_x0 {lo hi m : ℝ} {v v' : ℝ → ℝ} (hlh : lo ≤ hi) (hm : 0 < m)
    (hvd : ∀ x ∈ Icc lo hi, HasDerivAt v (v' x) x) (hvm : ∀ x ∈ Icc lo hi, m ≤ v' x)
    (hva : v lo ≤ 0) (hvb : 0 ≤ v hi) :
    ∃ x0 ∈ Icc lo hi, v x0 = 0 ∧ ∀ x ∈ Icc lo hi, x ≠ x0 → v x ≠ 0 := by
  have hvcont : ContinuousOn v (Icc lo hi) := fun x hx => (hvd x hx).continuousAt.continuousWithinAt
  have hsm := chart_mono (lo := lo) (hi := hi) hm hvd hvm
  obtain ⟨x0, hx0, hvx0⟩ := intermediate_value_Icc hlh hvcont (show (0 : ℝ) ∈ Icc (v lo) (v hi) from ⟨hva, hvb⟩)
  exact ⟨x0, hx0, hvx0, fun x hx hne hv => hne (hsm.injOn hx hx0 (by rw [hv, hvx0]))⟩

/-- **Abstract remainder integral** for any chart family `σ : ℝ → ℝ → ℝ` (`c ↦ σ c`)
(`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem remainder_integral_gen (h : E4cAll) (h4b : E4b) (h4bL : E4bLobe) (σ : ℝ → ℝ → ℝ)
    {C Apw Pd KC Cd Ka K1 Kv Tt tm Vb Cs0 W Kb Kl : ℝ} (hC : 0 < C) (hApw : 0 ≤ Apw) (hPd : 0 ≤ Pd)
    (hKC : 0 ≤ KC) (hCd : 0 ≤ Cd) (hKa : 0 ≤ Ka) (hK1 : 0 ≤ K1) (hKv : 0 ≤ Kv) (hTt : 0 ≤ Tt) (htm : 0 < tm)
    (hVb : 0 ≤ Vb) (hCs0 : 0 ≤ Cs0) (hW0 : 0 ≤ W) (hKb : 0 < Kb) (hKl : 0 < Kl) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {c lo hi : ℝ}, 3 ≤ c → lo ≤ hi → hi - lo ≤ W →
      ∀ (pw Cpre Cs Aa τ hX Et : ℝ → ℝ),
      (∀ x ∈ Icc lo hi, HasDerivAt (σ c) (deriv (σ c) x) x) →
      (∀ x ∈ Icc lo hi, 1 / (4 * lam c) ≤ deriv (σ c) x) →
      ContinuousOn (deriv (σ c)) (Icc lo hi) →
      (∀ x ∈ Icc lo hi, HasDerivAt (fun y => kappaComb * deriv (σ c) y)
        (deriv (fun y => kappaComb * deriv (σ c) y) x) x ∧
        |deriv (fun y => kappaComb * deriv (σ c) y) x| ≤ Kv * c ^ (2 / 3 : ℝ)) →
      kappaComb * σ c lo ≤ -1 → -(Vb / lam c) ≤ kappaComb * σ c lo →
      1 ≤ kappaComb * σ c hi → kappaComb * σ c hi ≤ Vb / lam c →
      Kb ≤ kappaComb * σ c hi * c ^ (-(2 / 3) : ℝ) →
      Kl ≤ -(kappaComb * σ c lo) * c ^ (-(2 / 3) : ℝ) →
      (∀ x ∈ Icc lo hi, HasDerivAt pw (deriv pw x) x) →
      (∀ x ∈ Icc lo hi, |pw x| ≤ Apw * c ^ (-(1 / 3) : ℝ) ∧ |deriv pw x| ≤ Pd * c ^ (-(1 / 3) : ℝ)) →
      (∀ x ∈ Icc lo hi, HasDerivAt Cpre (deriv Cpre x) x) →
      (∀ x ∈ Icc lo hi, |Cpre x| ≤ KC ∧ |deriv Cpre x| ≤ Cd) →
      ContinuousOn Cs (Icc lo hi) → (∀ x ∈ Icc lo hi, |Cs x| ≤ Cs0) →
      (∀ x ∈ Icc lo hi, HasDerivAt Aa (deriv Aa x) x) →
      (∀ x ∈ Icc lo hi, |Aa x| ≤ Ka * c ^ (-(2 / 3) : ℝ) ∧ |deriv Aa x| ≤ K1 * c ^ (-(2 / 3) : ℝ)) →
      ContinuousOn τ (Icc lo hi) → (∀ x ∈ Ioo lo hi, HasDerivAt τ (deriv τ x) x) →
      (∀ x ∈ Icc lo hi, 0 < τ x ∧ τ x < 1) →
      (∀ x ∈ Icc lo hi, tm * (c ^ (-(2 / 3) : ℝ) * Real.log c) ≤ τ x) →
      (∀ x ∈ Icc lo hi, |deriv τ x| ≤ Tt * (c ^ (-(2 / 3) : ℝ) * Real.log c)) →
      ContinuousOn hX (Icc lo hi) →
      (∀ x ∈ Icc lo hi, Et x = hX x -
        Cpre x * c ^ (1 / 3 : ℝ) * Ihalf (-(kappaComb * σ c x)) (τ x) -
        Cs x * c ^ (-(1 / 3) : ℝ) * J32 (kappaComb * σ c x) (τ x) -
        Aa x * (airyAi (-(kappaComb * σ c x)) * airyAi' (-(kappaComb * σ c x))) *
          (if 1 ≤ kappaComb * σ c x then 1 else 0)) →
      (∀ x ∈ Icc lo hi, -1 < kappaComb * σ c x →
        |Et x| ≤ C * (c ^ (-(2 / 3) : ℝ) * (1 + max (kappaComb * σ c x) 0) ^ (-(1 / 2) : ℝ) + c⁻¹ +
          c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + max (kappaComb * σ c x) 0) ^ (1 / 2 : ℝ) *
            Real.exp (-(2 ^ (2 / 3 : ℝ) * τ x * max (kappaComb * σ c x) 0)))) →
      (∀ x ∈ Icc lo hi, kappaComb * σ c x ≤ -1 →
        |Et x| ≤ C * (c ^ (-(2 / 3) : ℝ) * Real.exp (-(|kappaComb * σ c x| ^ (3 / 2 : ℝ) / C)) +
          c ^ (-(3 / 2) : ℝ))) →
      IntervalIntegrable (fun x =>
        pw x * Cpre x * c ^ (1 / 3 : ℝ) * (Ihalf (-(kappaComb * σ c x)) (τ x) -
          windowLaplaceMain (kappaComb * σ c x) (τ x)) +
        pw x * (Cs x * c ^ (-(1 / 3) : ℝ) * (J32 (kappaComb * σ c x) (τ x) -
          windowJ32Main (kappaComb * σ c x) (τ x))) +
        pw x * (Aa x * (airyAi (-(kappaComb * σ c x)) * airyAi' (-(kappaComb * σ c x))) *
          (if 1 ≤ kappaComb * σ c x then 1 else 0)) +
        pw x * Et x) volume lo hi ∧
      |∫ x in lo..hi,
        (pw x * Cpre x * c ^ (1 / 3 : ℝ) * (Ihalf (-(kappaComb * σ c x)) (τ x) -
          windowLaplaceMain (kappaComb * σ c x) (τ x)) +
        pw x * (Cs x * c ^ (-(1 / 3) : ℝ) * (J32 (kappaComb * σ c x) (τ x) -
          windowJ32Main (kappaComb * σ c x) (τ x))) +
        pw x * (Aa x * (airyAi (-(kappaComb * σ c x)) * airyAi' (-(kappaComb * σ c x))) *
          (if 1 ≤ kappaComb * σ c x then 1 else 0)) +
        pw x * Et x)| ≤ K * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
  obtain ⟨C1, hC1, h4⟩ := id h4b
  obtain ⟨CL, hCL, h4L⟩ := id h4bL
  obtain ⟨BI, hBI, hIb⟩ := ihalf_bdd h4b h4bL
  set β : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) with hβ
  have hβ0 : 0 < β := by positivity
  have hsp : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  set k0 : ℝ := kTip ^ (-(2 / 3) : ℝ) with hk0
  have hk0p : 0 < k0 := Real.rpow_pos_of_pos kTip_pos _
  have hκ := kappaComb_pos
  set μ : ℝ := 4 * k0 / kappaComb with hμ
  have hμp : 0 < μ := by positivity
  set A0 : ℝ := √π / β * (Apw * KC) with hA0
  set A1 : ℝ := √π / β * (Pd * KC + Apw * Cd) with hA1
  have hA0n : 0 ≤ A0 := by positivity
  have hA1n : 0 ≤ A1 := by positivity
  obtain ⟨Kp, hKp0, hKp⟩ := pterm_integral h h4b h4bL (A0 := A0) (A1 := A1) (Kv := Kv) (Tt := Tt) (V' := Vb / k0)
    (μ := μ) (Kb := Kb) (Kl := Kl) hA0n hA1n hKv hTt (by positivity) hμp hKb hKl
  set K4 : ℝ := C1 + Real.sqrt (4 * β) with hK4
  have hK4n : 0 ≤ K4 := by positivity
  set Ke : ℝ := (4 * Apw * k0 / kappaComb) * C *
    (C + Vb / k0 + (1 + C) + 2 * (Vb / k0) + 2 + 2 * Real.sqrt (Vb / k0) + 2 * (Vb / k0) + 1 +
      1 / (β * tm) + 2 / (β * tm * Real.sqrt (β * tm))) with hKe
  set Kj : ℝ := (4 * Apw * Cs0 * k0 / kappaComb) *
    (CL * CL + 2 * (C1 + K4) + (C1 + K4) * (Vb / k0 + 1)) with hKj
  set Ko : ℝ := 18 * (2 * Apw * Ka * k0 / kappaComb) +
    9 * W * ((Pd * Ka + Apw * K1) * (2 * k0 / kappaComb) + Apw * Ka * Kv * (8 * k0 ^ 2 / kappaComb ^ 2)) with hKo
  have hKe0 : 0 ≤ Ke := by positivity
  have hKj0 : 0 ≤ Kj := by positivity
  have hKo0 : 0 ≤ Ko := by positivity
  refine ⟨Kp + Kj + Ko + Ke, by positivity, ?_⟩
  intro c lo hi hc hlh hWd pw Cpre Cs Aa τ hX Et hσ hσm hσc hv2 hva hvaV hvb hvbV hvbK hvlK hpwd hpw hCpd hCp hCsc hCs
    hAad hAa hτc hτd hτr hτl hτ' hXc hEt hE1 hE2
  have hc0 : 0 < c := by linarith only [hc]
  have hc1 : 1 ≤ c := by linarith only [hc]
  have hℓ := UpperA5GxErr.log_ge_one hc
  have hla := UpperE7.lam_pos' hc0
  set L : ℝ := c ^ (-(1 / 3) : ℝ) with hLdef
  have hL : 0 < L := Real.rpow_pos_of_pos hc0 _
  have hL2 : c ^ (-(2 / 3) : ℝ) = L ^ 2 := by
    rw [hLdef, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hL2' : c ^ (2 / 3 : ℝ) = (L ^ 2)⁻¹ := by
    rw [← hL2, ← Real.rpow_neg hc0.le]; norm_num
  have hLc : L * c ^ (1 / 3 : ℝ) = 1 := by
    rw [hLdef, ← Real.rpow_add hc0]; norm_num
  have hlam : lam c = k0 * L ^ 2 := by rw [UpperE1.lam_eq hc0, hL2]
  have hlo : lo ∈ Icc lo hi := ⟨le_rfl, hlh⟩
  have hhi : hi ∈ Icc lo hi := ⟨hlh, le_rfl⟩
  set v : ℝ → ℝ := fun x => kappaComb * σ c x with hvdef
  set v' : ℝ → ℝ := fun x => kappaComb * deriv (σ c) x with hv'def
  have hvd : ∀ x ∈ Icc lo hi, HasDerivAt v (v' x) x := fun x hx => (hσ x hx).const_mul kappaComb
  have hv'c : ContinuousOn v' (Icc lo hi) := continuousOn_const.mul hσc
  have hvcont : ContinuousOn v (Icc lo hi) := fun x hx => (hvd x hx).continuousAt.continuousWithinAt
  set m0 : ℝ := kappaComb / (4 * lam c) with hm0def
  have hm0 : 0 < m0 := by positivity
  have hvmin : ∀ x ∈ Icc lo hi, m0 ≤ v' x := by
    intro x hx
    have e : m0 = kappaComb * (1 / (4 * lam c)) := by rw [hm0def]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (hσm x hx) hκ.le
  obtain ⟨x0, hx0, hvx0, hv0⟩ := chart_x0 hlh hm0 hvd hvmin (by linarith only [hva]) (by linarith only [hvb])
  have hτ1 : ∀ x ∈ Icc lo hi, 0 < τ x := fun x hx => (hτr x hx).1
  have hpwc : ContinuousOn pw (Icc lo hi) := fun x hx => (hpwd x hx).continuousAt.continuousWithinAt
  have hCpc : ContinuousOn Cpre (Icc lo hi) := fun x hx => (hCpd x hx).continuousAt.continuousWithinAt
  have hAac : ContinuousOn Aa (Icc lo hi) := fun x hx => (hAad x hx).continuousAt.continuousWithinAt
  have hpm : AEStronglyMeasurable pw (volume.restrict (Icc lo hi)) := hpwc.aestronglyMeasurable measurableSet_Icc
  have hCpm : AEStronglyMeasurable Cpre (volume.restrict (Icc lo hi)) := hCpc.aestronglyMeasurable measurableSet_Icc
  have hCsm : AEStronglyMeasurable Cs (volume.restrict (Icc lo hi)) := hCsc.aestronglyMeasurable measurableSet_Icc
  have hAam : AEStronglyMeasurable Aa (volume.restrict (Icc lo hi)) := hAac.aestronglyMeasurable measurableSet_Icc
  have hXm : AEStronglyMeasurable hX (volume.restrict (Icc lo hi)) := hXc.aestronglyMeasurable measurableSet_Icc
  have hvm : AEStronglyMeasurable v (volume.restrict (Icc lo hi)) := hvcont.aestronglyMeasurable measurableSet_Icc
  have hτm : AEStronglyMeasurable τ (volume.restrict (Icc lo hi)) := hτc.aestronglyMeasurable measurableSet_Icc
  have hIm : AEStronglyMeasurable (fun x => Ihalf (-(v x)) (τ x)) (volume.restrict (Icc lo hi)) := by
    have hD := dv_aesm h hvcont hτc hτr hv0
    have hmn := main_aesm hvm hτm
    refine (hmn.sub (hD.const_mul (√π / β))).congr (Eventually.of_forall fun x => ?_)
    simp only [windowPprimDv]
    have e : √π / β * (-(β / √π) * (Ihalf (-(v x)) (τ x) - windowLaplaceMain (v x) (τ x))) =
        -(Ihalf (-(v x)) (τ x) - windowLaplaceMain (v x) (τ x)) := by
      field_simp
    show windowLaplaceMain (v x) (τ x) - √π / β * (-(β / √π) * _) = _
    rw [e]; ring
  have hJm : AEStronglyMeasurable (fun x => J32 (v x) (τ x)) (volume.restrict (Icc lo hi)) :=
    j32_curve_aesm hvcont hτc hτ1
  have hcm : AEStronglyMeasurable (fun x => windowJ32Main (v x) (τ x)) (volume.restrict (Icc lo hi)) :=
    comp_aesm hvm hτm
  have hEom : AEStronglyMeasurable (fun x => Aa x * (airyAi (-(v x)) * airyAi' (-(v x))) *
      (if 1 ≤ v x then 1 else 0)) (volume.restrict (Icc lo hi)) := by
    have hai : AEStronglyMeasurable (fun x => airyAi (-(v x)) * airyAi' (-(v x))) (volume.restrict (Icc lo hi)) := by
      have hc1 : Continuous airyAi := continuous_airyAi
      have hc2 : Continuous airyAi' := continuous_airyAi'
      have := ((hc1.comp_continuousOn hvcont.neg).mul (hc2.comp_continuousOn hvcont.neg))
      exact this.aestronglyMeasurable measurableSet_Icc
    have hit : AEStronglyMeasurable (fun x => if 1 ≤ v x then (1 : ℝ) else 0) (volume.restrict (Icc lo hi)) := by
      have : Measurable (fun w : ℝ => if 1 ≤ w then (1 : ℝ) else 0) :=
        Measurable.ite measurableSet_Ici measurable_const measurable_const
      exact (this.comp_aemeasurable hvm.aemeasurable).aestronglyMeasurable
    exact (hAam.mul hai).mul hit
  have hg1 : ∀ x ∈ Icc lo hi, 1 ≤ v x →
      |J32 (v x) (τ x) - windowJ32Main (v x) (τ x)| ≤ C1 / v x := by
    intro x hx hv1
    have := (h4 (τ x) (hτr x hx).1 (hτr x hx).2).2.2.2.1 (v x) hv1
    have hp : 0 < v x := by linarith only [hv1]
    simp only [windowJ32Main, hp, ite_true]
    exact this
  have hg2 : ∀ x ∈ Icc lo hi, |v x| ≤ 4 → |J32 (v x) (τ x) - windowJ32Main (v x) (τ x)| ≤ K4 := by
    intro x hx hv4
    have hJ := (h4 (τ x) (hτr x hx).1 (hτr x hx).2).2.2.2.2.1 (v x) hv4
    have hmain : |windowJ32Main (v x) (τ x)| ≤ Real.sqrt (4 * β) := by
      unfold windowJ32Main
      split_ifs with hp
      · rw [abs_of_nonneg (by positivity), ← Real.sqrt_eq_rpow]
        have h1 : Real.exp (-(β * τ x * v x)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : 0 ≤ β * τ x * v x := by have := (hτr x hx).1; positivity
          linarith only [this]
        have h2 : Real.sqrt (β * v x) ≤ Real.sqrt (4 * β) :=
          Real.sqrt_le_sqrt (by have := (abs_le.mp hv4).2; nlinarith only [this, hβ0])
        have h3 := Real.sqrt_nonneg (β * v x)
        nlinarith only [h1, h2, h3, Real.exp_pos (-(β * τ x * v x))]
      · simp
    have := abs_sub (J32 (v x) (τ x)) (windowJ32Main (v x) (τ x))
    linarith only [this, hJ, hmain]
  have hg3 : ∀ x ∈ Icc lo hi, v x ≤ -1 → |J32 (v x) (τ x) - windowJ32Main (v x) (τ x)| ≤
      CL * Real.exp (-(|v x| ^ (3 / 2 : ℝ) / CL)) := by
    intro x hx hv
    have := h4L (τ x) (hτr x hx).1 (hτr x hx).2 (v x) hv
    have hp : ¬ 0 < v x := by linarith only [hv]
    simp only [windowJ32Main, hp, ite_false, sub_zero]
    nlinarith only [this, abs_nonneg (Ihalf (-(v x)) (τ x))]
  have hgb : ∀ x ∈ Icc lo hi, |J32 (v x) (τ x) - windowJ32Main (v x) (τ x)| ≤ C1 + K4 + CL := by
    intro x hx
    have hK4' : 0 ≤ K4 := hK4n
    rcases le_or_gt 1 (v x) with h1 | h1
    · have h1' := hg1 x hx h1
      have h2' : C1 / v x ≤ C1 := by
        rw [div_le_iff₀ (by linarith only [h1])]; nlinarith only [h1, hC1]
      linarith only [h1', h2', hCL, hK4']
    · rcases le_or_gt (-4) (v x) with h2 | h2
      · have := hg2 x hx (abs_le.mpr ⟨h2, by linarith only [h1]⟩)
        linarith only [this, hC1, hCL]
      · have := hg3 x hx (by linarith only [h2])
        have he : CL * Real.exp (-(|v x| ^ (3 / 2 : ℝ) / CL)) ≤ CL := by
          refine mul_le_of_le_one_right hCL.le ?_
          rw [Real.exp_le_one_iff]
          have : 0 ≤ |v x| ^ (3 / 2 : ℝ) / CL := by positivity
          linarith only [this]
        linarith only [this, he, hC1, hK4']
  have hpwb : ∀ x ∈ Icc lo hi, |pw x| ≤ Apw * c ^ (-(1 / 3) : ℝ) := fun x hx => (hpw x hx).1
  have hE := etilde_integral_gen (σ c) hc hlh pw Et τ hC hApw htm hVb hσ hσm hσc hva hvaV hvb hvbV hpwb hτl hE1 hE2
  have hJ := j32_integral_gen (σ c) hc hlh pw Cs (fun x => J32 (v x) (τ x) - windowJ32Main (v x) (τ x)) (Cl := CL) (Cj := C1)
    (K4 := K4) hCL hC1.le hK4n hApw hCs0 hVb hσ hσm hσc hva hvb hvbV hpwb hCs hg1 hg2 hg3
  have hO := eodd_integral_gen (σ c) hc hlh hWd pw Aa (fun x => pw x * (Aa x * (airyAi (-(v x)) * airyAi' (-(v x))) *
      (if 1 ≤ v x then 1 else 0))) hApw hPd hKa hK1 hKv hσ hσm hσc hv2 hpwd hAad hpw hAa
    (by linarith only [hva]) hvb (fun x _ => rfl)
  set Wc : ℝ → ℝ := fun x => -(√π / β) * (pw x * Cpre x * c ^ (1 / 3 : ℝ)) with hWcdef
  set Wc' : ℝ → ℝ := fun x => -(√π / β) * ((deriv pw x * Cpre x + pw x * deriv Cpre x) * c ^ (1 / 3 : ℝ)) with hWc'def
  have hc13 : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hWd' : ∀ x ∈ Icc lo hi, HasDerivAt Wc (Wc' x) x := by
    intro x hx
    have := (((hpwd x hx).mul (hCpd x hx)).mul_const (c ^ (1 / 3 : ℝ))).const_mul (-(√π / β))
    exact this
  have hW' : ∀ x ∈ Icc lo hi, |Wc x| ≤ A0 ∧ |Wc' x| ≤ A1 := by
    intro x hx
    have hs0 : 0 ≤ √π / β := by positivity
    constructor
    · simp only [hWcdef]
      rw [abs_mul, abs_neg, abs_of_nonneg hs0, abs_mul, abs_mul, abs_of_pos hc13]
      have h1 : |pw x| * |Cpre x| ≤ (Apw * L) * KC :=
        mul_le_mul (hpwb x hx) (hCp x hx).1 (abs_nonneg _) (by positivity)
      calc √π / β * (|pw x| * |Cpre x| * c ^ (1 / 3 : ℝ)) ≤ √π / β * ((Apw * L) * KC * c ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hc13.le) hs0
        _ = A0 := by
            have e : (Apw * L) * KC * c ^ (1 / 3 : ℝ) = Apw * KC * (L * c ^ (1 / 3 : ℝ)) := by ring
            rw [e, hLc, mul_one, hA0]
    · simp only [hWc'def]
      rw [abs_mul, abs_neg, abs_of_nonneg hs0, abs_mul, abs_of_pos hc13]
      have h1 : |deriv pw x * Cpre x + pw x * deriv Cpre x| ≤ (Pd * L) * KC + (Apw * L) * Cd := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul (hpw x hx).2 (hCp x hx).1 (abs_nonneg _) (by positivity)
        · rw [abs_mul]; exact mul_le_mul (hpwb x hx) (hCp x hx).2 (abs_nonneg _) (by positivity)
      calc √π / β * (|deriv pw x * Cpre x + pw x * deriv Cpre x| * c ^ (1 / 3 : ℝ)) ≤
            √π / β * (((Pd * L) * KC + (Apw * L) * Cd) * c ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hc13.le) hs0
        _ = A1 := by
            have e : ((Pd * L) * KC + (Apw * L) * Cd) * c ^ (1 / 3 : ℝ) = Pd * KC + Apw * Cd := by
              have : ((Pd * L) * KC + (Apw * L) * Cd) * c ^ (1 / 3 : ℝ) = (Pd * KC + Apw * Cd) * (L * c ^ (1 / 3 : ℝ)) := by
                ring
              rw [this, hLc, mul_one]
            rw [e, hA1]
  have hvm' : ∀ x ∈ Icc lo hi, 1 ≤ μ * c ^ (-(2 / 3) : ℝ) * v' x := by
    intro x hx
    have h1 : μ * c ^ (-(2 / 3) : ℝ) * m0 = 1 := by
      rw [hL2, hμ, hm0def, hlam]; field_simp
    have := mul_le_mul_of_nonneg_left (hvmin x hx) (by positivity : 0 ≤ μ * c ^ (-(2 / 3) : ℝ))
    linarith only [h1, this]
  have hVb' : Vb / lam c = Vb / k0 * c ^ (2 / 3 : ℝ) := by
    rw [hlam, hL2']; field_simp
  have hPres := hKp hc hlh v v' (deriv v') Wc Wc' τ (deriv τ) hvd hv'c hvm' hv2 hWd' hW' hτc hτd hτr hτ'
    (by linarith only [hva]) (by rw [← hVb']; exact hvaV) hvb (by rw [← hVb']; exact hvbV) hvbK hvlK
  obtain ⟨iPW, bPW⟩ := hPres
  have hfP : ∀ x ∈ Icc lo hi, pw x * Cpre x * c ^ (1 / 3 : ℝ) * (Ihalf (-(v x)) (τ x) - windowLaplaceMain (v x) (τ x)) =
      Wc x * windowPprimDv (v x) (τ x) := by
    intro x hx
    simp only [hWcdef, windowPprimDv]
    have e : √π / β * (β / √π) = 1 := by field_simp
    calc _ = (√π / β * (β / √π)) * (pw x * Cpre x * c ^ (1 / 3 : ℝ) *
          (Ihalf (-(v x)) (τ x) - windowLaplaceMain (v x) (τ x))) := by rw [e, one_mul]
      _ = _ := by ring
  have iP : IntervalIntegrable (fun x => pw x * Cpre x * c ^ (1 / 3 : ℝ) * (Ihalf (-(v x)) (τ x) -
      windowLaplaceMain (v x) (τ x))) volume lo hi := by
    refine iPW.congr (fun x hx => ?_)
    rw [uIoc_of_le hlh] at hx
    exact (hfP x ⟨hx.1.le, hx.2⟩).symm
  have bP : |∫ x in lo..hi, pw x * Cpre x * c ^ (1 / 3 : ℝ) * (Ihalf (-(v x)) (τ x) -
      windowLaplaceMain (v x) (τ x))| ≤ Kp * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
    rw [intervalIntegral.integral_congr (g := fun x => Wc x * windowPprimDv (v x) (τ x)) (fun x hx => by
      rw [uIcc_of_le hlh] at hx; exact hfP x hx)]
    exact bPW
  have iJ : IntervalIntegrable (fun x => pw x * (Cs x * L * (J32 (v x) (τ x) - windowJ32Main (v x) (τ x))))
      volume lo hi := by
    refine intInt_of_bdd (B := Apw * L * (Cs0 * L * (C1 + K4 + CL))) hlh ?_ fun x hx => ?_
    · exact hpm.mul ((hCsm.mul aestronglyMeasurable_const).mul (hJm.sub hcm))
    · rw [abs_mul, abs_mul, abs_mul, abs_of_pos hL]
      have h1 := hpwb x hx
      have h2 := hCs x hx
      have h3 := hgb x hx
      have h4' : 0 ≤ C1 + K4 + CL := by positivity
      exact mul_le_mul h1 (mul_le_mul (mul_le_mul_of_nonneg_right h2 hL.le) h3 (abs_nonneg _) (by positivity))
        (by positivity) (by positivity)
  have hφc : ContinuousOn (fun x => Aa x * (airyAi (-(v x)) * airyAi' (-(v x)))) (Icc lo hi) :=
    hAac.mul ((continuous_airyAi.comp_continuousOn hvcont.neg).mul (continuous_airyAi'.comp_continuousOn hvcont.neg))
  obtain ⟨Bφ, hBφ⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc hφc
  have hBφ0 : 0 ≤ Bφ := (norm_nonneg _).trans (hBφ lo hlo)
  have iO : IntervalIntegrable (fun x => pw x * (Aa x * (airyAi (-(v x)) * airyAi' (-(v x))) *
      (if 1 ≤ v x then 1 else 0))) volume lo hi := by
    refine intInt_of_bdd (B := Apw * L * (Bφ * 1)) hlh (hpm.mul hEom) fun x hx => ?_
    rw [abs_mul, abs_mul]
    have h1 := hpwb x hx
    have h2 := hBφ x hx
    rw [Real.norm_eq_abs] at h2
    have h3 : |(if 1 ≤ v x then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
    exact mul_le_mul h1 (mul_le_mul h2 h3 (abs_nonneg _) hBφ0) (by positivity) (by positivity)
  have hJc : ContinuousOn (fun x => J32 (v x) (τ x)) (Icc lo hi) := j32_curve_cont hvcont hτc hτ1
  have iE0 : IntervalIntegrable (fun x => pw x * hX x - pw x * Cpre x * c ^ (1 / 3 : ℝ) * Ihalf (-(v x)) (τ x) -
      pw x * (Cs x * L * J32 (v x) (τ x)) - pw x * (Aa x * (airyAi (-(v x)) * airyAi' (-(v x))) *
        (if 1 ≤ v x then 1 else 0))) volume lo hi := by
    refine ((?_ : IntervalIntegrable (fun x => pw x * hX x) volume lo hi).sub ?_ |>.sub ?_).sub iO
    · exact (hpwc.mul hXc).intervalIntegrable_of_Icc hlh
    · refine intInt_of_bdd (B := Apw * L * KC * c ^ (1 / 3 : ℝ) * BI) hlh
        (((hpm.mul hCpm).mul aestronglyMeasurable_const).mul hIm) fun x hx => ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc13]
      have h1 := hpwb x hx
      have h2 := (hCp x hx).1
      have h3 := hIb (τ x) (hτr x hx).1 (hτr x hx).2 (v x)
      exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) le_rfl hc13.le (by positivity))
        h3 (abs_nonneg _) (by positivity)
    · exact (hpwc.mul ((hCsc.mul continuousOn_const).mul hJc)).intervalIntegrable_of_Icc hlh
  have iE : IntervalIntegrable (fun x => pw x * Et x) volume lo hi := by
    refine iE0.congr (fun x hx => ?_)
    rw [uIoc_of_le hlh] at hx
    have := hEt x ⟨hx.1.le, hx.2⟩
    simp only [this]
    ring
  have bE : |∫ x in lo..hi, pw x * Et x| ≤ Ke * (c ^ (-(4 / 3) : ℝ) * Real.log c) := hE
  have bJ : |∫ x in lo..hi, pw x * (Cs x * L * (J32 (v x) (τ x) - windowJ32Main (v x) (τ x)))| ≤
      Kj * (c ^ (-(4 / 3) : ℝ) * Real.log c) := hJ
  have bO : |∫ x in lo..hi, pw x * (Aa x * (airyAi (-(v x)) * airyAi' (-(v x))) *
      (if 1 ≤ v x then 1 else 0))| ≤ Ko * (c ^ (-(4 / 3) : ℝ) * Real.log c) := hO
  refine ⟨((iP.add iJ).add iO).add iE, ?_⟩
  rw [intervalIntegral.integral_add ((iP.add iJ).add iO) iE, intervalIntegral.integral_add (iP.add iJ) iO,
    intervalIntegral.integral_add iP iJ]
  set IP := ∫ x in lo..hi, pw x * Cpre x * c ^ (1 / 3 : ℝ) * (Ihalf (-(v x)) (τ x) - windowLaplaceMain (v x) (τ x)) with hIP
  set IJ := ∫ x in lo..hi, pw x * (Cs x * L * (J32 (v x) (τ x) - windowJ32Main (v x) (τ x))) with hIJ
  set IO := ∫ x in lo..hi, pw x * (Aa x * (airyAi (-(v x)) * airyAi' (-(v x))) * (if 1 ≤ v x then 1 else 0)) with hIO
  set IE := ∫ x in lo..hi, pw x * Et x with hIE
  have t1 := abs_add_le (IP + IJ + IO) IE
  have t2 := abs_add_le (IP + IJ) IO
  have t3 := abs_add_le IP IJ
  have e : (Kp + Kj + Ko + Ke) * (c ^ (-(4 / 3) : ℝ) * Real.log c) =
      Kp * (c ^ (-(4 / 3) : ℝ) * Real.log c) + Kj * (c ^ (-(4 / 3) : ℝ) * Real.log c) +
        Ko * (c ^ (-(4 / 3) : ℝ) * Real.log c) + Ke * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by ring
  have key : |IP + IJ + IO + IE| ≤ (Kp + Kj + Ko + Ke) * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
    rw [e]
    linarith only [t1, t2, t3, bP, bE, bJ, bO]
  exact key

/-- **General-weight remainder integral** over `D : OuterTipDatum`
(`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem remainder_integralOf (D : OuterTipDatum) (h : E4cAll) (h4b : E4b) (h4bL : E4bLobe) (P : CutoffParams)
    {C Apw Pd KC Cd Ka K1 Kv Tt tm Vb Cs0 W Kb Kl : ℝ} (hC : 0 < C) (hApw : 0 ≤ Apw) (hPd : 0 ≤ Pd)
    (hKC : 0 ≤ KC) (hCd : 0 ≤ Cd) (hKa : 0 ≤ Ka) (hK1 : 0 ≤ K1) (hKv : 0 ≤ Kv) (hTt : 0 ≤ Tt) (htm : 0 < tm)
    (hVb : 0 ≤ Vb) (hCs0 : 0 ≤ Cs0) (hW0 : 0 ≤ W) (hKb : 0 < Kb) (hKl : 0 < Kl) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {c lo hi : ℝ}, 3 ≤ c → lo ≤ hi → hi - lo ≤ W →
      ∀ (pw Cpre Cs Aa τ hX Et : ℝ → ℝ),
      (∀ x ∈ Icc lo hi, HasDerivAt (UpperE1.sigmaHatOf D P c) (deriv (UpperE1.sigmaHatOf D P c) x) x) →
      (∀ x ∈ Icc lo hi, 1 / (4 * lam c) ≤ deriv (UpperE1.sigmaHatOf D P c) x) →
      ContinuousOn (deriv (UpperE1.sigmaHatOf D P c)) (Icc lo hi) →
      (∀ x ∈ Icc lo hi, HasDerivAt (fun y => kappaComb * deriv (UpperE1.sigmaHatOf D P c) y)
        (deriv (fun y => kappaComb * deriv (UpperE1.sigmaHatOf D P c) y) x) x ∧
        |deriv (fun y => kappaComb * deriv (UpperE1.sigmaHatOf D P c) y) x| ≤ Kv * c ^ (2 / 3 : ℝ)) →
      kappaComb * UpperE1.sigmaHatOf D P c lo ≤ -1 → -(Vb / lam c) ≤ kappaComb * UpperE1.sigmaHatOf D P c lo →
      1 ≤ kappaComb * UpperE1.sigmaHatOf D P c hi → kappaComb * UpperE1.sigmaHatOf D P c hi ≤ Vb / lam c →
      Kb ≤ kappaComb * UpperE1.sigmaHatOf D P c hi * c ^ (-(2 / 3) : ℝ) →
      Kl ≤ -(kappaComb * UpperE1.sigmaHatOf D P c lo) * c ^ (-(2 / 3) : ℝ) →
      (∀ x ∈ Icc lo hi, HasDerivAt pw (deriv pw x) x) →
      (∀ x ∈ Icc lo hi, |pw x| ≤ Apw * c ^ (-(1 / 3) : ℝ) ∧ |deriv pw x| ≤ Pd * c ^ (-(1 / 3) : ℝ)) →
      (∀ x ∈ Icc lo hi, HasDerivAt Cpre (deriv Cpre x) x) →
      (∀ x ∈ Icc lo hi, |Cpre x| ≤ KC ∧ |deriv Cpre x| ≤ Cd) →
      ContinuousOn Cs (Icc lo hi) → (∀ x ∈ Icc lo hi, |Cs x| ≤ Cs0) →
      (∀ x ∈ Icc lo hi, HasDerivAt Aa (deriv Aa x) x) →
      (∀ x ∈ Icc lo hi, |Aa x| ≤ Ka * c ^ (-(2 / 3) : ℝ) ∧ |deriv Aa x| ≤ K1 * c ^ (-(2 / 3) : ℝ)) →
      ContinuousOn τ (Icc lo hi) → (∀ x ∈ Ioo lo hi, HasDerivAt τ (deriv τ x) x) →
      (∀ x ∈ Icc lo hi, 0 < τ x ∧ τ x < 1) →
      (∀ x ∈ Icc lo hi, tm * (c ^ (-(2 / 3) : ℝ) * Real.log c) ≤ τ x) →
      (∀ x ∈ Icc lo hi, |deriv τ x| ≤ Tt * (c ^ (-(2 / 3) : ℝ) * Real.log c)) →
      ContinuousOn hX (Icc lo hi) →
      (∀ x ∈ Icc lo hi, Et x = hX x -
        Cpre x * c ^ (1 / 3 : ℝ) * Ihalf (-(kappaComb * UpperE1.sigmaHatOf D P c x)) (τ x) -
        Cs x * c ^ (-(1 / 3) : ℝ) * J32 (kappaComb * UpperE1.sigmaHatOf D P c x) (τ x) -
        Aa x * (airyAi (-(kappaComb * UpperE1.sigmaHatOf D P c x)) * airyAi' (-(kappaComb * UpperE1.sigmaHatOf D P c x))) *
          (if 1 ≤ kappaComb * UpperE1.sigmaHatOf D P c x then 1 else 0)) →
      (∀ x ∈ Icc lo hi, -1 < kappaComb * UpperE1.sigmaHatOf D P c x →
        |Et x| ≤ C * (c ^ (-(2 / 3) : ℝ) * (1 + max (kappaComb * UpperE1.sigmaHatOf D P c x) 0) ^ (-(1 / 2) : ℝ) + c⁻¹ +
          c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + max (kappaComb * UpperE1.sigmaHatOf D P c x) 0) ^ (1 / 2 : ℝ) *
            Real.exp (-(2 ^ (2 / 3 : ℝ) * τ x * max (kappaComb * UpperE1.sigmaHatOf D P c x) 0)))) →
      (∀ x ∈ Icc lo hi, kappaComb * UpperE1.sigmaHatOf D P c x ≤ -1 →
        |Et x| ≤ C * (c ^ (-(2 / 3) : ℝ) * Real.exp (-(|kappaComb * UpperE1.sigmaHatOf D P c x| ^ (3 / 2 : ℝ) / C)) +
          c ^ (-(3 / 2) : ℝ))) →
      IntervalIntegrable (fun x =>
        pw x * Cpre x * c ^ (1 / 3 : ℝ) * (Ihalf (-(kappaComb * UpperE1.sigmaHatOf D P c x)) (τ x) -
          windowLaplaceMain (kappaComb * UpperE1.sigmaHatOf D P c x) (τ x)) +
        pw x * (Cs x * c ^ (-(1 / 3) : ℝ) * (J32 (kappaComb * UpperE1.sigmaHatOf D P c x) (τ x) -
          windowJ32Main (kappaComb * UpperE1.sigmaHatOf D P c x) (τ x))) +
        pw x * (Aa x * (airyAi (-(kappaComb * UpperE1.sigmaHatOf D P c x)) * airyAi' (-(kappaComb * UpperE1.sigmaHatOf D P c x))) *
          (if 1 ≤ kappaComb * UpperE1.sigmaHatOf D P c x then 1 else 0)) +
        pw x * Et x) volume lo hi ∧
      |∫ x in lo..hi,
        (pw x * Cpre x * c ^ (1 / 3 : ℝ) * (Ihalf (-(kappaComb * UpperE1.sigmaHatOf D P c x)) (τ x) -
          windowLaplaceMain (kappaComb * UpperE1.sigmaHatOf D P c x) (τ x)) +
        pw x * (Cs x * c ^ (-(1 / 3) : ℝ) * (J32 (kappaComb * UpperE1.sigmaHatOf D P c x) (τ x) -
          windowJ32Main (kappaComb * UpperE1.sigmaHatOf D P c x) (τ x))) +
        pw x * (Aa x * (airyAi (-(kappaComb * UpperE1.sigmaHatOf D P c x)) * airyAi' (-(kappaComb * UpperE1.sigmaHatOf D P c x))) *
          (if 1 ≤ kappaComb * UpperE1.sigmaHatOf D P c x then 1 else 0)) +
        pw x * Et x)| ≤ K * (c ^ (-(4 / 3) : ℝ) * Real.log c) :=
  remainder_integral_gen h h4b h4bL (UpperE1.sigmaHatOf D P) hC hApw hPd hKC hCd hKa hK1 hKv hTt htm hVb hCs0 hW0 hKb hKl

theorem remainder_integral (h : E4cAll) (h4b : E4b) (h4bL : E4bLobe) (P : CutoffParams)
    {C Apw Pd KC Cd Ka K1 Kv Tt tm Vb Cs0 W Kb Kl : ℝ} (hC : 0 < C) (hApw : 0 ≤ Apw) (hPd : 0 ≤ Pd)
    (hKC : 0 ≤ KC) (hCd : 0 ≤ Cd) (hKa : 0 ≤ Ka) (hK1 : 0 ≤ K1) (hKv : 0 ≤ Kv) (hTt : 0 ≤ Tt) (htm : 0 < tm)
    (hVb : 0 ≤ Vb) (hCs0 : 0 ≤ Cs0) (hW0 : 0 ≤ W) (hKb : 0 < Kb) (hKl : 0 < Kl) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {c lo hi : ℝ}, 3 ≤ c → lo ≤ hi → hi - lo ≤ W →
      ∀ (pw Cpre Cs Aa τ hX Et : ℝ → ℝ),
      (∀ x ∈ Icc lo hi, HasDerivAt (sigmaHat P c) (deriv (sigmaHat P c) x) x) →
      (∀ x ∈ Icc lo hi, 1 / (4 * lam c) ≤ deriv (sigmaHat P c) x) →
      ContinuousOn (deriv (sigmaHat P c)) (Icc lo hi) →
      (∀ x ∈ Icc lo hi, HasDerivAt (fun y => kappaComb * deriv (sigmaHat P c) y)
        (deriv (fun y => kappaComb * deriv (sigmaHat P c) y) x) x ∧
        |deriv (fun y => kappaComb * deriv (sigmaHat P c) y) x| ≤ Kv * c ^ (2 / 3 : ℝ)) →
      kappaComb * sigmaHat P c lo ≤ -1 → -(Vb / lam c) ≤ kappaComb * sigmaHat P c lo →
      1 ≤ kappaComb * sigmaHat P c hi → kappaComb * sigmaHat P c hi ≤ Vb / lam c →
      Kb ≤ kappaComb * sigmaHat P c hi * c ^ (-(2 / 3) : ℝ) →
      Kl ≤ -(kappaComb * sigmaHat P c lo) * c ^ (-(2 / 3) : ℝ) →
      (∀ x ∈ Icc lo hi, HasDerivAt pw (deriv pw x) x) →
      (∀ x ∈ Icc lo hi, |pw x| ≤ Apw * c ^ (-(1 / 3) : ℝ) ∧ |deriv pw x| ≤ Pd * c ^ (-(1 / 3) : ℝ)) →
      (∀ x ∈ Icc lo hi, HasDerivAt Cpre (deriv Cpre x) x) →
      (∀ x ∈ Icc lo hi, |Cpre x| ≤ KC ∧ |deriv Cpre x| ≤ Cd) →
      ContinuousOn Cs (Icc lo hi) → (∀ x ∈ Icc lo hi, |Cs x| ≤ Cs0) →
      (∀ x ∈ Icc lo hi, HasDerivAt Aa (deriv Aa x) x) →
      (∀ x ∈ Icc lo hi, |Aa x| ≤ Ka * c ^ (-(2 / 3) : ℝ) ∧ |deriv Aa x| ≤ K1 * c ^ (-(2 / 3) : ℝ)) →
      ContinuousOn τ (Icc lo hi) → (∀ x ∈ Ioo lo hi, HasDerivAt τ (deriv τ x) x) →
      (∀ x ∈ Icc lo hi, 0 < τ x ∧ τ x < 1) →
      (∀ x ∈ Icc lo hi, tm * (c ^ (-(2 / 3) : ℝ) * Real.log c) ≤ τ x) →
      (∀ x ∈ Icc lo hi, |deriv τ x| ≤ Tt * (c ^ (-(2 / 3) : ℝ) * Real.log c)) →
      ContinuousOn hX (Icc lo hi) →
      (∀ x ∈ Icc lo hi, Et x = hX x -
        Cpre x * c ^ (1 / 3 : ℝ) * Ihalf (-(kappaComb * sigmaHat P c x)) (τ x) -
        Cs x * c ^ (-(1 / 3) : ℝ) * J32 (kappaComb * sigmaHat P c x) (τ x) -
        Aa x * (airyAi (-(kappaComb * sigmaHat P c x)) * airyAi' (-(kappaComb * sigmaHat P c x))) *
          (if 1 ≤ kappaComb * sigmaHat P c x then 1 else 0)) →
      (∀ x ∈ Icc lo hi, -1 < kappaComb * sigmaHat P c x →
        |Et x| ≤ C * (c ^ (-(2 / 3) : ℝ) * (1 + max (kappaComb * sigmaHat P c x) 0) ^ (-(1 / 2) : ℝ) + c⁻¹ +
          c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + max (kappaComb * sigmaHat P c x) 0) ^ (1 / 2 : ℝ) *
            Real.exp (-(2 ^ (2 / 3 : ℝ) * τ x * max (kappaComb * sigmaHat P c x) 0)))) →
      (∀ x ∈ Icc lo hi, kappaComb * sigmaHat P c x ≤ -1 →
        |Et x| ≤ C * (c ^ (-(2 / 3) : ℝ) * Real.exp (-(|kappaComb * sigmaHat P c x| ^ (3 / 2 : ℝ) / C)) +
          c ^ (-(3 / 2) : ℝ))) →
      IntervalIntegrable (fun x =>
        pw x * Cpre x * c ^ (1 / 3 : ℝ) * (Ihalf (-(kappaComb * sigmaHat P c x)) (τ x) -
          windowLaplaceMain (kappaComb * sigmaHat P c x) (τ x)) +
        pw x * (Cs x * c ^ (-(1 / 3) : ℝ) * (J32 (kappaComb * sigmaHat P c x) (τ x) -
          windowJ32Main (kappaComb * sigmaHat P c x) (τ x))) +
        pw x * (Aa x * (airyAi (-(kappaComb * sigmaHat P c x)) * airyAi' (-(kappaComb * sigmaHat P c x))) *
          (if 1 ≤ kappaComb * sigmaHat P c x then 1 else 0)) +
        pw x * Et x) volume lo hi ∧
      |∫ x in lo..hi,
        (pw x * Cpre x * c ^ (1 / 3 : ℝ) * (Ihalf (-(kappaComb * sigmaHat P c x)) (τ x) -
          windowLaplaceMain (kappaComb * sigmaHat P c x) (τ x)) +
        pw x * (Cs x * c ^ (-(1 / 3) : ℝ) * (J32 (kappaComb * sigmaHat P c x) (τ x) -
          windowJ32Main (kappaComb * sigmaHat P c x) (τ x))) +
        pw x * (Aa x * (airyAi (-(kappaComb * sigmaHat P c x)) * airyAi' (-(kappaComb * sigmaHat P c x))) *
          (if 1 ≤ kappaComb * sigmaHat P c x then 1 else 0)) +
        pw x * Et x)| ≤ K * (c ^ (-(4 / 3) : ℝ) * Real.log c) :=
  remainder_integral_gen h h4b h4bL (sigmaHat P) hC hApw hPd hKC hCd hKa hK1 hKv hTt htm hVb hCs0 hW0 hKb hKl

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatRemainder.remainder_integralOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms remainder_integralOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatRemainder.remainder_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms remainder_integral

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatRemainder
