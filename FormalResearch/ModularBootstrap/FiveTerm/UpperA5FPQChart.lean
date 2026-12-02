module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQtJet
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPLaurentChart

/-! # A5 defect, `Q` structure: the chart data `Gτ`, `X_h` (c-free `C²` functions of the strip height)

`C⁴` local inverse `g` of `τ` at `ξ_*`, `Qt = P ∘ g` (`P = y²` explicit), `q = dslope Qt 0`, and the two `c`-free functions
`Gτ = √q₀ (1 - Qt) Qt' / q^{3/2}`, `X_h = -dslope q 0 / q - q₀ Qt`, both `C²` near `0`.
Class: proved. -/

@[expose] public section

open Set Filter Topology Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQChart

open FiveTerm.UpperDesign UpperA5FPQtJet UpperA5FPLaurentChart FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Upper.Ramped FiveTerm.OuterStrip

theorem contDiff_Pn (n : ℕ) : ContDiff ℝ n Pfun := by
  have hcd : ContDiff ℝ n (fun x : ℝ => Real.cosh (π * x)) :=
    Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)
  exact (hcd.sub contDiff_const).div (hcd.add contDiff_const) cosh_add_ne

/-- A `C⁴` local inverse of `τ` near `ξ_*` that agrees with `langerTauInv` on `[0, ε)`. -/
theorem local_inverse4 : ∃ (g : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ ContDiffAt ℝ 4 g 0 ∧ HasDerivAt g 1 0 ∧ g 0 = xiStar ∧
    (∀ᶠ s in 𝓝 (0 : ℝ), langerTau (g s) = s) ∧
    ∀ s, 0 ≤ s → s < ε → g s = langerTauInv s := by
  have hca : ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) langerTau xiStar :=
    (contDiffOn_langerTau 4).contDiffAt (Ioi_mem_nhds xiStar_pos)
  let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.refl ℝ ℝ
  have hf' : HasFDerivAt langerTau (f' : ℝ →L[ℝ] ℝ) xiStar := by
    have := hasDerivAt_langerTau_xiStar.hasFDerivAt
    convert this using 1
    ext; simp [f']
  have hn : ((4 : ℕ) : WithTop ℕ∞) ≠ 0 := by norm_num
  have hsf := hca.hasStrictFDerivAt hf' hn
  have hτ0 : langerTau xiStar = 0 := langerTau_xiStar
  have hgimg : hca.localInverse hf' hn (langerTau xiStar) = xiStar := hca.localInverse_apply_image hf' hn
  have hgcd := hca.to_localInverse hf' hn
  rw [hτ0] at hgimg hgcd
  have hright := hsf.eventually_right_inverse
  rw [hτ0] at hright
  have hgd : HasDerivAt (hca.localInverse hf' hn) 1 0 := by
    have := hsf.to_localInverse.hasFDerivAt.hasDerivAt
    rw [hτ0] at this
    have e : (f'.symm : ℝ →L[ℝ] ℝ) 1 = 1 := by simp [f']
    rw [e] at this
    exact this
  have hgc : ContinuousAt (hca.localInverse hf' hn) 0 := hgd.continuousAt
  have hpos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < hca.localInverse hf' hn s :=
    hgc.eventually (lt_mem_nhds (by rw [hgimg]; exact xiStar_pos))
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < hca.localInverse hf' hn s ∧
      langerTau (hca.localInverse hf' hn s) = s := hpos.and hright
  obtain ⟨ε, hε, hεU⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨hca.localInverse hf' hn, ε, hε, hgcd, hgd, hgimg, hright, ?_⟩
  intro s hs0 hsε
  have hd : dist s 0 < ε := by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]; exact hsε
  obtain ⟨h1, h2⟩ := hεU hd
  have h3 : xiStar ≤ langerTauInv s := (langerTauInv_spec hs0).1
  have h4 : 0 < langerTauInv s := lt_of_lt_of_le xiStar_pos h3
  exact langerTau_strictMonoOn.injOn h1 h4 (h2.trans (langerTau_langerTauInv hs0).symm)


theorem yOfX_sq_P {x : ℝ} (hx : xiStar ≤ x) : yOfX x ^ 2 = Pfun x := by
  rw [UpperE1.yOfX_sq_eq hx]; rfl

/-- The `C⁴` chart function `Qt(τ) = y(x(τ))²` and its basic properties on a small interval. -/
theorem qt_data : ∃ (ρ : ℝ) (Qt : ℝ → ℝ), 0 < ρ ∧ ContDiffOn ℝ 4 Qt (Ioo (-ρ) ρ) ∧ Qt 0 = 0 ∧
    deriv Qt 0 = π / (2 * √2) ∧
    (∀ τ ∈ Ioo (-ρ) ρ, π / (4 * √2) < dslope Qt 0 τ ∧ |Qt τ| ≤ 1 / 4) ∧
    (∀ τ, 0 ≤ τ → τ < ρ → yOfX (langerTauInv τ) ^ 2 = Qt τ) ∧
    (∀ x, xiStar ≤ x → langerTau x < ρ → yOfX x ^ 2 = Qt (langerTau x)) ∧
    deriv (deriv Qt) 0 = 7 * π ^ 2 / 30 := by
  obtain ⟨g, ε, hε, hgc, hgd, hg0, hgτ, hgeq⟩ := local_inverse4
  set Qt : ℝ → ℝ := Pfun ∘ g with hQtdef
  have hQt : ContDiffAt ℝ 4 Qt 0 := ((contDiff_Pn 4).contDiffAt (x := g 0)).comp 0 hgc
  have hev := hQt.eventually (by simp)
  obtain ⟨ρ1, hρ1, hρ1U⟩ := Metric.eventually_nhds_iff.mp hev
  have hQt0 : Qt 0 = 0 := by
    simp only [hQtdef, Function.comp, hg0]
    unfold Pfun
    rw [cosh_pi_xiStar]; simp
  have hq0 : (π / (2 * √2)) = π / (2 * √2) := rfl
  have hQtd : HasDerivAt Qt (π / (2 * √2)) 0 := by
    have := (hg0 ▸ ((hasDerivAt_P xiStar).congr_deriv dP_xiStar) : HasDerivAt Pfun (π / (2 * √2)) (g 0)).comp 0 hgd
    simpa using this
  have hder : deriv Qt 0 = π / (2 * √2) := hQtd.deriv
  have hon : ∀ ρ ≤ ρ1, ContDiffOn ℝ 4 Qt (Ioo (-ρ) ρ) := by
    intro ρ hρ τ hτ
    refine ContDiffAt.contDiffWithinAt (hρ1U ?_)
    rw [Real.dist_eq, sub_zero]
    exact abs_lt.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hU : IsOpen (Ioo (-ρ1) ρ1) := isOpen_Ioo
  have h0U : (0 : ℝ) ∈ Ioo (-ρ1) ρ1 := ⟨by linarith, hρ1⟩
  have hQ4 : ContDiffOn ℝ (3 + 1 : ℕ) Qt (Ioo (-ρ1) ρ1) := by exact_mod_cast hon ρ1 le_rfl
  have hJ := UpperE7.contDiffOn_dslope_joint hU (convex_Ioo _ _) 3 hQ4
  have hq : ContDiffOn ℝ 3 (dslope Qt 0) (Ioo (-ρ1) ρ1) := by
    have := hJ.comp (f := fun τ : ℝ => (τ, (0 : ℝ))) (by fun_prop : ContDiff ℝ 3 _).contDiffOn
      (fun τ hτ => ⟨hτ, h0U⟩)
    exact_mod_cast this
  have hqc : ContinuousAt (dslope Qt 0) 0 := hq.continuousOn.continuousAt (hU.mem_nhds h0U)
  have hqv : dslope Qt 0 0 = π / (2 * √2) := by rw [dslope_same, hder]
  have hQc : ContinuousAt Qt 0 := hQtd.continuousAt
  have hpos : 0 < π / (4 * √2) := by positivity
  have hlt : π / (4 * √2) < π / (2 * √2) := by
    have : 0 < √2 := by positivity
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [Real.pi_pos, this]
  have hev2 : ∀ᶠ τ in 𝓝 (0 : ℝ), π / (4 * √2) < dslope Qt 0 τ ∧ |Qt τ| ≤ 1 / 4 := by
    refine (hqc.eventually (lt_mem_nhds (a := π / (4 * √2)) (by rw [hqv]; exact hlt))).and ?_
    have : ContinuousAt (fun τ => |Qt τ|) 0 := hQc.abs
    exact this.eventually (gt_mem_nhds (a := 1 / 4) (by simp only [hQt0, abs_zero]; norm_num) |>.mono fun τ h => h.le) 
  have hev3 : ∀ᶠ τ in 𝓝 (0 : ℝ), τ ∈ Ioo (-ρ1) ρ1 :=  hU.mem_nhds h0U
  obtain ⟨ρ2, hρ2, hρ2U⟩ := Metric.eventually_nhds_iff.mp (hev2.and hev3)
  refine ⟨min ρ2 (min ρ1 ε), Qt, lt_min hρ2 (lt_min hρ1 hε), hon _ ((min_le_right _ _).trans (min_le_left _ _)),
    hQt0, hder, ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    have : dist τ 0 < ρ2 := by
      rw [Real.dist_eq, sub_zero]
      exact abs_lt.mpr ⟨by linarith [hτ.1, min_le_left ρ2 (min ρ1 ε)], by linarith [hτ.2, min_le_left ρ2 (min ρ1 ε)]⟩
    exact (hρ2U this).1
  · intro τ hτ0 hτ
    have hτε : τ < ε := lt_of_lt_of_le hτ ((min_le_right _ _).trans (min_le_right _ _))
    have hge : xiStar ≤ langerTauInv τ := (langerTauInv_spec hτ0).1
    rw [yOfX_sq_P hge]
    simp only [hQtdef, Function.comp, hgeq τ hτ0 hτε]
  · intro x hx hxρ
    have hτ0 : 0 ≤ langerTau x := by
      rcases hx.eq_or_lt with h | h
      · rw [← h, langerTau_xiStar]
      · exact (langerTau_pos_of_gt h).le
    have hτε : langerTau x < ε := lt_of_lt_of_le hxρ ((min_le_right _ _).trans (min_le_right _ _))
    rw [yOfX_sq_P hx]
    simp only [hQtdef, Function.comp, hgeq _ hτ0 hτε, langerTauInv_langerTau hx]
  · exact Qt_deriv2 (hgc.of_le (by norm_num)) hgd hg0 hgτ

/-- The `c`-free amplitude `Gτ = √q₀ (1 - Qt) Qt' / q^{3/2}`, `q = dslope Qt 0`. -/
noncomputable def Gt (Qt : ℝ → ℝ) (τ : ℝ) : ℝ :=
  √(π / (2 * √2)) * (1 - Qt τ) * deriv Qt τ / (dslope Qt 0 τ * √(dslope Qt 0 τ))

/-- The `c`-free tip exponent profile `X_h = -dslope q 0 / q - q₀ Qt` (`q₀ = π/(2√2)`). -/
noncomputable def Xh (Qt : ℝ → ℝ) (τ : ℝ) : ℝ :=
  -(dslope (dslope Qt 0) 0 τ) / dslope Qt 0 τ - π / (2 * √2) * Qt τ

theorem chart_smooth {Qt : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hQ : ContDiffOn ℝ 4 Qt (Ioo (-ρ) ρ))
    (hq : ∀ τ ∈ Ioo (-ρ) ρ, 0 < dslope Qt 0 τ) :
    ContDiffOn ℝ 2 (Gt Qt) (Ioo (-ρ) ρ) ∧ ContDiffOn ℝ 2 (Xh Qt) (Ioo (-ρ) ρ) := by
  have hU : IsOpen (Ioo (-ρ) ρ) := isOpen_Ioo
  have h0U : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith, hρ⟩
  have hQ4 : ContDiffOn ℝ (3 + 1 : ℕ) Qt (Ioo (-ρ) ρ) := by exact_mod_cast hQ
  have hJ := UpperE7.contDiffOn_dslope_joint hU (convex_Ioo _ _) 3 hQ4
  have hq3 : ContDiffOn ℝ 3 (dslope Qt 0) (Ioo (-ρ) ρ) := by
    have := hJ.comp (f := fun τ : ℝ => (τ, (0 : ℝ))) (by fun_prop : ContDiff ℝ 3 _).contDiffOn
      (fun τ hτ => ⟨hτ, h0U⟩)
    exact_mod_cast this
  have hq3' : ContDiffOn ℝ (2 + 1 : ℕ) (dslope Qt 0) (Ioo (-ρ) ρ) := by exact_mod_cast hq3
  have hJ2 := UpperE7.contDiffOn_dslope_joint hU (convex_Ioo _ _) 2 hq3'
  have hr : ContDiffOn ℝ 2 (dslope (dslope Qt 0) 0) (Ioo (-ρ) ρ) := by
    have := hJ2.comp (f := fun τ : ℝ => (τ, (0 : ℝ))) (by fun_prop : ContDiff ℝ 2 _).contDiffOn
      (fun τ hτ => ⟨hτ, h0U⟩)
    exact_mod_cast this
  have hd : ContDiffOn ℝ 3 (deriv Qt) (Ioo (-ρ) ρ) := hQ.deriv_of_isOpen hU (by norm_cast)
  have hQ2 : ContDiffOn ℝ 2 Qt (Ioo (-ρ) ρ) := hQ.of_le (by norm_num)
  have hq2 : ContDiffOn ℝ 2 (dslope Qt 0) (Ioo (-ρ) ρ) := hq3.of_le (by norm_num)
  have hd2 : ContDiffOn ℝ 2 (deriv Qt) (Ioo (-ρ) ρ) := hd.of_le (by norm_num)
  have hsq : ContDiffOn ℝ 2 (fun τ => √(dslope Qt 0 τ)) (Ioo (-ρ) ρ) := by
    intro τ hτ
    exact ((hq2.contDiffAt (hU.mem_nhds hτ)).sqrt (hq τ hτ).ne').contDiffWithinAt
  refine ⟨?_, ?_⟩
  · unfold Gt
    refine ((contDiffOn_const.mul (contDiffOn_const.sub hQ2)).mul hd2).div (hq2.mul hsq) ?_
    intro τ hτ
    exact (mul_pos (hq τ hτ) (Real.sqrt_pos.2 (hq τ hτ))).ne'
  · unfold Xh
    exact (hr.neg.div hq2 (fun τ hτ => (hq τ hτ).ne')).sub (contDiffOn_const.mul hQ2)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQChart.local_inverse4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms local_inverse4

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQChart.qt_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qt_data

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQChart.chart_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chart_smooth

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQChart
