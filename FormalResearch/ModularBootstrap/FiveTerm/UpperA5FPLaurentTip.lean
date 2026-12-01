module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Slit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPExt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7ChartDslopeJoint

/-! # A5 step R4: the slit primitives are odd-Laurent in the strip height

Abstract part.  Let `Qt` be `C³` near `0` with `Qt 0 = 0`, `Qt' 0 > 0` (think `Qt(τ) = y(x(τ))²`).  Then for small `τ > 0`
`bandRegularPrimitive (√Qt τ) = (τ √τ)⁻¹ Ha τ` and `bandTipPrimitive (√Qt τ) = (τ √τ)⁻¹ Hb τ` with `Ha, Hb` globally `C²`
(`Ha = τ q^{-1/2} R_a(τ q)`, `Hb = q^{-3/2} R_b(τ q)`, `q = dslope Qt 0`).  Hence `τ^{-3/2}` times a `C²` function: no constant term.
Class: proved. -/

@[expose] public section

open Set Filter Topology Metric

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPLaurentTip

open FiveTerm.UpperDesign UpperA5FPExt UpperE7 UpperA5Slit

/-- `R_a(u) = -1 - u + 4u/(1+u)`: `bandRegularPrimitive y = y⁻¹ R_a(y²)`. -/
noncomputable def Ra (u : ℝ) : ℝ := -1 - u + 4 * u / (1 + u)
/-- `R_b(u) = -1/3 + u - u² + u³/3`: `bandTipPrimitive y = y⁻³ R_b(y²)`. -/
noncomputable def Rb (u : ℝ) : ℝ := -1 / 3 + u - u ^ 2 + u ^ 3 / 3

theorem bandReg_eq {y : ℝ} (hy : 0 < y) : bandRegularPrimitive y = y⁻¹ * Ra (y ^ 2) := by
  unfold bandRegularPrimitive Ra
  have : 1 + y ^ 2 ≠ 0 := by positivity
  field_simp

theorem bandTip_eq {y : ℝ} (hy : 0 < y) : bandTipPrimitive y = (y ^ 3)⁻¹ * Rb (y ^ 2) := by
  unfold bandTipPrimitive Rb
  field_simp

theorem rp32 {τ : ℝ} (hτ : 0 < τ) : τ ^ (-(3 / 2) : ℝ) = (τ * √τ)⁻¹ := by
  rw [Real.rpow_neg hτ.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hτ, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

theorem Ra_cd {u : ℝ → ℝ} {τ : ℝ} {n : WithTop ℕ∞} (hu : ContDiffAt ℝ n u τ) (h : 1 + u τ ≠ 0) :
    ContDiffAt ℝ n (fun τ => Ra (u τ)) τ := by
  unfold Ra
  exact ((contDiffAt_const (c := (-1 : ℝ))).sub hu).add (((contDiffAt_const (c := (4 : ℝ))).mul hu).div
    (contDiffAt_const.add hu) h)

theorem Rb_cd {u : ℝ → ℝ} {τ : ℝ} {n : WithTop ℕ∞} (hu : ContDiffAt ℝ n u τ) :
    ContDiffAt ℝ n (fun τ => Rb (u τ)) τ := by
  unfold Rb
  exact ((contDiffAt_const.add hu).sub (hu.pow 2)).add ((hu.pow 3).div_const 3)

/-- The `C²` profile functions. -/
noncomputable def profA (Qt : ℝ → ℝ) (τ : ℝ) : ℝ :=
  τ * (√(dslope Qt 0 τ))⁻¹ * Ra (τ * dslope Qt 0 τ)
noncomputable def profB (Qt : ℝ → ℝ) (τ : ℝ) : ℝ :=
  (√(dslope Qt 0 τ) * dslope Qt 0 τ)⁻¹ * Rb (τ * dslope Qt 0 τ)

theorem laurent_abstract {Qt : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hQ : ContDiffOn ℝ 3 Qt (Ioo (-r) r))
    (h0 : Qt 0 = 0) (hd : 0 < deriv Qt 0) :
    ∃ r' : ℝ, 0 < r' ∧ ∃ Ha Hb : ℝ → ℝ, ContDiff ℝ 2 Ha ∧ ContDiff ℝ 2 Hb ∧
      Ha 0 = 0 ∧ deriv Ha 0 = -(√(deriv Qt 0))⁻¹ ∧ Hb 0 = -(1 / 3) * (√(deriv Qt 0) * deriv Qt 0)⁻¹ ∧
      deriv Hb 0 = (√(deriv Qt 0) * deriv Qt 0 ^ 2)⁻¹ * deriv (deriv Qt) 0 / 4 + (√(deriv Qt 0))⁻¹ ∧
      ∀ τ ∈ Ioo (0 : ℝ) r', 0 < Qt τ ∧ bandRegularPrimitive (√(Qt τ)) = (τ * √τ)⁻¹ * Ha τ ∧
        bandTipPrimitive (√(Qt τ)) = (τ * √τ)⁻¹ * Hb τ := by
  have hU : IsOpen (Ioo (-r) r) := isOpen_Ioo
  have h0U : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have hQ3 : ContDiffOn ℝ (2 + 1 : ℕ) Qt (Ioo (-r) r) := by exact_mod_cast hQ
  have hJ := contDiffOn_dslope_joint hU (convex_Ioo _ _) 2 hQ3
  have hq : ContDiffOn ℝ 2 (dslope Qt 0) (Ioo (-r) r) := by
    have := hJ.comp (f := fun τ : ℝ => (τ, (0 : ℝ))) (by fun_prop : ContDiff ℝ 2 _).contDiffOn
      (fun τ hτ => ⟨hτ, h0U⟩)
    exact_mod_cast this
  have hq0 : dslope Qt 0 0 = deriv Qt 0 := dslope_same _ _
  have hqc : ContinuousAt (dslope Qt 0) 0 :=
    (hq.continuousOn.continuousAt (hU.mem_nhds h0U))
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), τ ∈ Ioo (-r) r ∧ 0 < dslope Qt 0 τ ∧ 0 < 1 + τ * dslope Qt 0 τ := by
    filter_upwards [hU.mem_nhds h0U, hqc.eventually (lt_mem_nhds (a := 0) (by rw [hq0]; exact hd)),
      (continuousAt_id.mul hqc).eventually (lt_mem_nhds (a := -1) (by simp))] with τ h1 h2 h3
    exact ⟨h1, h2, by simp at h3; linarith⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.eventually_nhds_iff.mp hev
  have hball : ∀ τ ∈ Ioo (-ε) ε, τ ∈ Ioo (-r) r ∧ 0 < dslope Qt 0 τ ∧ 0 < 1 + τ * dslope Qt 0 τ := by
    intro τ hτ
    apply hεU
    rw [Real.dist_eq, sub_zero]
    exact abs_lt.mpr hτ
  have hdiff : ∀ τ ∈ Ioo (-ε) ε, ContDiffAt ℝ 2 (dslope Qt 0) τ := fun τ hτ =>
    hq.contDiffAt (hU.mem_nhds (hball τ hτ).1)
  have hu : ∀ τ ∈ Ioo (-ε) ε, ContDiffAt ℝ 2 (fun τ => τ * dslope Qt 0 τ) τ := fun τ hτ =>
    contDiffAt_id.mul (hdiff τ hτ)
  have cA : ContDiffOn ℝ 2 (profA Qt) (Ioo (-ε) ε) := by
    intro τ hτ
    refine ContDiffAt.contDiffWithinAt ?_
    have hp := (hball τ hτ).2.1
    exact (contDiffAt_id.mul (((hdiff τ hτ).sqrt hp.ne').inv (Real.sqrt_pos.2 hp).ne')).mul
      (Ra_cd (hu τ hτ) (hball τ hτ).2.2.ne')
  have cB : ContDiffOn ℝ 2 (profB Qt) (Ioo (-ε) ε) := by
    intro τ hτ
    refine ContDiffAt.contDiffWithinAt ?_
    have hp := (hball τ hτ).2.1
    exact (((hdiff τ hτ).sqrt hp.ne').mul (hdiff τ hτ)).inv
      (mul_pos (Real.sqrt_pos.2 hp) hp).ne' |>.mul (Rb_cd (hu τ hτ))
  obtain ⟨Ha, hHa, hHaeq⟩ := smooth_ext (f := profA Qt) (r1 := ε / 2) (R := ε) (by linarith) (by linarith) cA
  obtain ⟨Hb, hHb, hHbeq⟩ := smooth_ext (f := profB Qt) (r1 := ε / 2) (R := ε) (by linarith) (by linarith) cB
  have h00 : |(0 : ℝ)| < ε / 2 := by rw [abs_zero]; linarith
  have hε0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hnhd : ∀ᶠ τ in 𝓝 (0 : ℝ), |τ| < ε / 2 := by
    have : ContinuousAt (fun τ : ℝ => |τ|) 0 := continuous_abs.continuousAt
    exact this.eventually (gt_mem_nhds (by show |(0 : ℝ)| < ε / 2; rw [abs_zero]; linarith))
  refine ⟨ε / 2, by linarith, Ha, Hb, hHa, hHb, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hHaeq 0 h00]; simp [profA]
  · have hpos : 0 < dslope Qt 0 0 := by rw [hq0]; exact hd
    have hφ : DifferentiableAt ℝ (fun τ => (√(dslope Qt 0 τ))⁻¹ * Ra (τ * dslope Qt 0 τ)) 0 := by
      have := ((((hdiff 0 hε0).sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne').mul
        (Ra_cd (hu 0 hε0) (hball 0 hε0).2.2.ne'))
      exact this.differentiableAt (by norm_num)
    have hder := (hasDerivAt_id (0 : ℝ)).mul hφ.hasDerivAt
    have hev2 : (fun τ => id τ * ((√(dslope Qt 0 τ))⁻¹ * Ra (τ * dslope Qt 0 τ))) =ᶠ[𝓝 0] Ha := by
      filter_upwards [hnhd] with τ hτ
      rw [hHaeq τ hτ]; simp only [profA, id]; ring
    have := (hder.congr_of_eventuallyEq hev2.symm).deriv
    rw [this]
    simp [Ra]
  · rw [hHbeq 0 h00]; simp [profB, Rb]; ring
  · have hpos : 0 < dslope Qt 0 0 := by rw [hq0]; exact hd
    set h := dslope Qt 0 with hh
    have hd0 : ContDiffAt ℝ 2 h 0 := hdiff 0 hε0
    have hh' : HasDerivAt h (deriv h 0) 0 := (hd0.differentiableAt (by norm_num)).hasDerivAt
    have hd2 : DifferentiableAt ℝ (deriv h) 0 :=
      (hd0.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hevd : ∀ᶠ τ in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 h τ := hd0.eventually (by simp)
    have hglob : (Qt : ℝ → ℝ) = fun τ => id τ * h τ := by
      funext τ
      have := sub_smul_dslope Qt 0 τ
      simp only [smul_eq_mul, sub_zero, h0] at this
      simp only [id]; linarith
    have hderf : (deriv Qt) =ᶠ[𝓝 0] fun τ => h τ + τ * deriv h τ := by
      filter_upwards [hevd] with τ hτ
      have : HasDerivAt (fun τ => id τ * h τ) (1 * h τ + id τ * deriv h τ) τ :=
        (hasDerivAt_id τ).mul (hτ.differentiableAt (by norm_num)).hasDerivAt
      rw [hglob, this.deriv]; simp
    have hdd : HasDerivAt (deriv Qt) (deriv h 0 + (1 * deriv h 0 + 0 * deriv (deriv h) 0)) 0 :=
      (hh'.add ((hasDerivAt_id (0 : ℝ)).mul hd2.hasDerivAt)).congr_of_eventuallyEq hderf
    have hdd2 : deriv (deriv Qt) 0 = 2 * deriv h 0 := by rw [hdd.deriv]; ring
    have hsq : HasDerivAt (fun τ => √(h τ)) (deriv h 0 / (2 * √(h 0))) 0 := hh'.sqrt hpos.ne'
    have hs0 : 0 < √(h 0) := Real.sqrt_pos.2 hpos
    have hA := hsq.mul hh'
    have hAne : √(h 0) * h 0 ≠ 0 := (mul_pos hs0 hpos).ne'
    have hAi := hA.inv hAne
    have hu := (hasDerivAt_id (0 : ℝ)).mul hh'
    have hRb : HasDerivAt Rb 1 0 := by
      have h1 : HasDerivAt (fun u : ℝ => -1 / 3 + u - u ^ 2 + u ^ 3 / 3) 1 0 := by
        have := ((((hasDerivAt_const (0 : ℝ) (-1 / 3 : ℝ)).add (hasDerivAt_id (0 : ℝ))).sub
          ((hasDerivAt_id (0 : ℝ)).pow 2)).add (((hasDerivAt_id (0 : ℝ)).pow 3).div_const 3))
        exact this.congr_deriv (by simp)
      have h2 : Rb = fun u : ℝ => -1 / 3 + u - u ^ 2 + u ^ 3 / 3 := by funext u; simp [Rb]
      rw [h2]
      exact h1
    have hRc : HasDerivAt (fun τ => Rb (τ * h τ)) (1 * (1 * h 0 + 0 * deriv h 0)) 0 := by
      have hu0 : (fun τ : ℝ => id τ * h τ) 0 = 0 := by simp
      have := (hRb.comp_of_eq (x := (0 : ℝ)) hu (by simp))
      simpa [Function.comp_def, id] using this
    have hall : HasDerivAt (fun τ => (√(h τ) * h τ)⁻¹ * Rb (τ * h τ))
        ((-(deriv h 0 / (2 * √(h 0)) * h 0 + √(h 0) * deriv h 0) / (√(h 0) * h 0) ^ 2) * Rb (0 * h 0) +
          (√(h 0) * h 0)⁻¹ * (1 * (1 * h 0 + 0 * deriv h 0))) 0 := hAi.mul hRc
    have hev2 : (fun τ => (√(h τ) * h τ)⁻¹ * Rb (τ * h τ)) =ᶠ[𝓝 0] Hb := by
      filter_upwards [hnhd] with τ hτ
      rw [hHbeq τ hτ]; rfl
    have hfin := (hall.congr_of_eventuallyEq hev2.symm).deriv
    rw [hfin, hdd2, ← hq0]
    have ha2 : √(h 0) ^ 2 = h 0 := Real.sq_sqrt hpos.le
    simp only [Rb]
    generalize √(h 0) = a at *
    generalize hq : deriv h 0 = q' at *
    rw [← ha2]
    field_simp
    ring
  · intro τ hτ
    have hτ' : τ ∈ Ioo (-ε) ε := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    obtain ⟨hUr, hqp, hq1⟩ := hball τ hτ'
    have hQt : Qt τ = τ * dslope Qt 0 τ := by
      have := sub_smul_dslope Qt 0 τ
      simp only [smul_eq_mul, sub_zero, h0] at this
      linarith
    have hτp : 0 < τ := hτ.1
    have hup : 0 < τ * dslope Qt 0 τ := mul_pos hτp hqp
    set q := dslope Qt 0 τ with hqdef
    have hsτ : 0 < √τ := Real.sqrt_pos.2 hτp
    have hsq : 0 < √q := Real.sqrt_pos.2 hqp
    have hy : √(Qt τ) = √τ * √q := by rw [hQt, Real.sqrt_mul hτp.le]
    have hyp : 0 < √(Qt τ) := Real.sqrt_pos.2 (hQt ▸ hup)
    have hy2 : √(Qt τ) ^ 2 = τ * q := by rw [Real.sq_sqrt (hQt ▸ hup).le, hQt]
    have hs2 : √τ ^ 2 = τ := Real.sq_sqrt hτp.le
    have hp2 : √q ^ 2 = q := Real.sq_sqrt hqp.le
    refine ⟨hQt ▸ hup, ?_, ?_⟩
    · rw [bandReg_eq hyp, hy2, hHaeq τ (by rw [abs_of_pos hτp]; linarith [hτ.2])]
      simp only [profA, ← hqdef]
      rw [hy]
      field_simp
    · rw [bandTip_eq hyp, hy2, hHbeq τ (by rw [abs_of_pos hτp]; linarith [hτ.2])]
      simp only [profB, ← hqdef]
      have h3 : (√τ * √q) ^ 3 = (τ * √τ) * (√q * q) := by
        calc (√τ * √q) ^ 3 = (√τ ^ 2 * √τ) * (√q ^ 2 * √q) := by ring
          _ = _ := by rw [hs2, hp2]; ring
      rw [hy, h3, mul_inv]
      ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPLaurentTip.laurent_abstract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms laurent_abstract

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPLaurentTip
