module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Skeleton
public import FormalResearch.Special.LangerHadamard

/-!
# A5 step R4 (tip analytics): the tip exponent `E` is smooth at the tip

`E(x) = ε_tip(c, x) - |a_1| λ/(κ τ(x))` (the exponent of `G_geo^full`, `tip_exponent_eq`) equals
`(|a_1| λ/κ) D(x)` with the `c`-free profile `D(x) = 2π cosh(πx)/(cosh²(πx) - 2) - 1/τ(x)`.
`D` has a removable singularity at `ξ_*`: the numerator `N = 2π cosh(πx) τ - (cosh²(πx) - 2)` vanishes to second order
(`τ(ξ_*) = 0`, `τ'(ξ_*) = 1`, `cosh(πξ_*) = √2`, `sinh(πξ_*) = 1`), so by Hadamard's lemma `D = N₂/(P₁ τ₁)` with
`C¹` factors.  Consequence (`tip_E_bound`): on `(ξ_*, ξ_*+r₀]`, `|E| ≤ K λ` and `|E'| ≤ K λ` uniformly in `c`.
Class: proved.
-/

@[expose] public section

open Real Filter Topology Set MeasureTheory Metric

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

open FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-- The `c`-free profile of the tip exponent. -/
noncomputable def tipD (x : ℝ) : ℝ :=
  2 * π * Real.cosh (π * x) / (Real.cosh (π * x) ^ 2 - 2) - 1 / langerTau x

/-- `ε_tip - |a_1|λ/(κ τ) = (|a_1| λ/κ) D`. -/
theorem tipE_eq {c x : ℝ} (hc : 0 < c) (hx : xiStar < x) :
    epsTip c x - |airyZero 1| * lam c / (kappaComb * langerTau x) =
      |airyZero 1| * lam c / kappaComb * tipD x := by
  have hb := betaTip_mul_rpow hc
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hl : 0 < lam c := by unfold lam lambdaComb; exact Real.rpow_pos_of_pos (mul_pos kTip_pos hc) _
  have hch : √2 < Real.cosh (π * x) := by
    rw [← cosh_pi_xiStar]
    have h1 : 0 < π * xiStar := mul_pos Real.pi_pos xiStar_pos
    exact Real.cosh_lt_cosh.2 (by
      rw [abs_of_pos h1, abs_of_pos (by nlinarith only [h1, hx, Real.pi_pos])]
      nlinarith only [hx, Real.pi_pos])
  have hu : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq : 0 < Real.cosh (π * x) - √2 := by linarith only [hch]
  have hs2 : 0 < √2 := by positivity
  have hp : 0 < Real.cosh (π * x) + √2 := by linarith only [hch, hs2]
  have hy := yOfX_sq hx.le
  have hτ : 0 < langerTau x := langerTau_pos_of_gt hx
  have hinv : (yOfX x) ^ (-2 : ℤ) - (yOfX x) ^ 2 = 4 * √2 * Real.cosh (π * x) / (Real.cosh (π * x) ^ 2 - 2) := by
    rw [zpow_neg, zpow_two, ← pow_two, hy]
    have : Real.cosh (π * x) ^ 2 - 2 = (Real.cosh (π * x) - √2) * (Real.cosh (π * x) + √2) := by nlinarith only [hu]
    rw [this]
    field_simp
    nlinarith only [hu]
  unfold epsTip tipD
  rw [hinv, hb]
  have hne : Real.cosh (π * x) ^ 2 - 2 ≠ 0 := by
    have : Real.cosh (π * x) ^ 2 - 2 = (Real.cosh (π * x) - √2) * (Real.cosh (π * x) + √2) := by nlinarith only [hu]
    rw [this]; positivity
  field_simp
  ring


/-- A `C¹` function on an open set has bounded value and derivative on a compact interval inside it. -/
theorem bdd_of_contDiffOn {h : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V) (hh : ContDiffOn ℝ 1 h V) {a b : ℝ}
    (hK : Icc a b ⊆ V) : ∃ K, ∀ x ∈ Icc a b, |h x| ≤ K ∧ |deriv h x| ≤ K := by
  have h1 : ContinuousOn h (Icc a b) := hh.continuousOn.mono hK
  have h2 : ContinuousOn (deriv h) (Icc a b) := (hh.continuousOn_deriv_of_isOpen hV le_rfl).mono hK
  obtain ⟨K1, hK1⟩ := isCompact_Icc.exists_bound_of_continuousOn h1
  obtain ⟨K2, hK2⟩ := isCompact_Icc.exists_bound_of_continuousOn h2
  exact ⟨max K1 K2, fun x hx => ⟨(hK1 x hx).trans (le_max_left _ _), (hK2 x hx).trans (le_max_right _ _)⟩⟩

/-- **The profile `D` is `C¹` up to the tip** (removable singularity): bounded with bounded derivative on
`(ξ_*, ξ_* + r₀]`. -/
theorem tipD_bound : ∃ r0 K : ℝ, 0 < r0 ∧ 0 ≤ K ∧
    ∀ x ∈ Ioc xiStar (xiStar + r0), |tipD x| ≤ K ∧ |deriv tipD x| ≤ K := by
  have hξ := xiStar_pos
  have hs2 : 0 < √2 := by positivity
  have hu : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set ρ : ℝ := xiStar / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hball : ball xiStar ρ ⊆ Ioi 0 := by
    intro x hx
    rw [mem_ball, Real.dist_eq, abs_lt] at hx
    show 0 < x
    linarith only [hx.1, hρ, hξ]
  set P : ℝ → ℝ := fun x => Real.cosh (π * x) ^ 2 - 2 with hPdef
  set N : ℝ → ℝ := fun x => 2 * π * Real.cosh (π * x) * langerTau x - P x with hNdef
  have hτ3 : ContDiffOn ℝ 3 langerTau (ball xiStar ρ) := (contDiffOn_langerTau 3).mono hball
  have hPs : ContDiff ℝ 3 P := by
    simp only [hPdef]
    exact ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).pow 2).sub contDiff_const
  have hN3 : ContDiffOn ℝ 3 N (ball xiStar ρ) := by
    simp only [hNdef]
    refine ContDiffOn.sub (ContDiffOn.mul ?_ hτ3) hPs.contDiffOn
    exact (contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id))).contDiffOn
  -- derivative data at the tip
  have hcosh : Real.cosh (π * xiStar) = √2 := cosh_pi_xiStar
  have hsinh : Real.sinh (π * xiStar) = 1 := sinh_pi_mul_xiStar
  have hc1 : HasDerivAt (fun x : ℝ => Real.cosh (π * x)) (Real.sinh (π * xiStar) * π) xiStar := by
    simpa using ((hasDerivAt_id xiStar).const_mul π).cosh
  have hP' : HasDerivAt P (2 * Real.cosh (π * xiStar) * (Real.sinh (π * xiStar) * π)) xiStar := by
    have := (hc1.pow 2).sub_const 2
    simp only [hPdef]
    simpa using this
  have hτ' : HasDerivAt langerTau 1 xiStar := hasDerivAt_langerTau_xiStar
  have hN' : HasDerivAt N 0 xiStar := by
    have := ((hc1.const_mul (2 * π)).mul hτ').sub hP'
    convert this using 1
    simp only [langerTau_xiStar, hcosh, hsinh]
    ring
  have hP0 : P xiStar = 0 := by simp only [hPdef, hcosh, hu]; ring
  have hN0 : N xiStar = 0 := by simp only [hNdef, hP0, langerTau_xiStar]; ring
  have hderivN : deriv N xiStar = 0 := hN'.deriv
  have hderivP : deriv P xiStar = 2 * π * √2 := by
    rw [hP'.deriv, hcosh, hsinh]; ring
  have hderivτ : deriv langerTau xiStar = 1 := hτ'.deriv
  -- Hadamard quotients
  set τ1 := dslope langerTau xiStar with hτ1
  set P1 := dslope P xiStar with hP1
  set N1 := dslope N xiStar with hN1
  set N2 := dslope N1 xiStar with hN2
  have hτ1c : ContDiffOn ℝ 2 τ1 (ball xiStar ρ) := contDiffOn_dslope 2 hτ3
  have hP1c : ContDiffOn ℝ 2 P1 (ball xiStar ρ) := contDiffOn_dslope 2 hPs.contDiffOn
  have hN1c : ContDiffOn ℝ 2 N1 (ball xiStar ρ) := contDiffOn_dslope 2 hN3
  have hN2c : ContDiffOn ℝ 1 N2 (ball xiStar ρ) := contDiffOn_dslope 1 hN1c
  have hτ1ξ : τ1 xiStar = 1 := by rw [hτ1, dslope_same, hderivτ]
  have hP1ξ : P1 xiStar = 2 * π * √2 := by rw [hP1, dslope_same, hderivP]
  have hN1ξ : N1 xiStar = 0 := by rw [hN1, dslope_same, hderivN]
  have eτ : ∀ x, langerTau x = (x - xiStar) * τ1 x := fun x => by
    have := sub_smul_dslope langerTau xiStar x
    rw [smul_eq_mul, langerTau_xiStar, sub_zero] at this
    exact this.symm
  have eP : ∀ x, P x = (x - xiStar) * P1 x := fun x => by
    have := sub_smul_dslope P xiStar x
    rw [smul_eq_mul, hP0, sub_zero] at this
    exact this.symm
  have eN : ∀ x, N x = (x - xiStar) ^ 2 * N2 x := fun x => by
    have h1 : (x - xiStar) * N1 x = N x := by
      have := sub_smul_dslope N xiStar x
      rw [smul_eq_mul, hN0, sub_zero] at this
      exact this
    have h2 : (x - xiStar) * N2 x = N1 x := by
      have := sub_smul_dslope N1 xiStar x
      rw [smul_eq_mul, hN1ξ, sub_zero] at this
      exact this
    rw [← h1, ← h2]; ring
  have hτ1pos : ∀ x, xiStar < x → 0 < τ1 x := fun x hx => by
    have h := langerTau_pos_of_gt hx
    rw [eτ x] at h
    exact pos_of_mul_pos_right h (by linarith only [hx])
  have hP1pos : ∀ x, xiStar < x → 0 < P1 x := fun x hx => by
    have hch : √2 < Real.cosh (π * x) := by
      rw [← cosh_pi_xiStar]
      have h1 : 0 < π * xiStar := mul_pos Real.pi_pos xiStar_pos
      exact Real.cosh_lt_cosh.2 (by
        rw [abs_of_pos h1, abs_of_pos (by nlinarith only [h1, hx, Real.pi_pos])]
        nlinarith only [hx, Real.pi_pos])
    have h : 0 < P x := by
      simp only [hPdef]; nlinarith only [hch, hu, hs2]
    rw [eP x] at h
    exact pos_of_mul_pos_right h (by linarith only [hx])
  set G : ℝ → ℝ := fun x => P1 x * τ1 x with hG
  have hGc : ContDiffOn ℝ 1 G (ball xiStar ρ) :=
    (hP1c.of_le (by norm_num)).mul (hτ1c.of_le (by norm_num))
  have hGpos : ∀ x ∈ Ico xiStar (xiStar + ρ), 0 < G x := fun x hx => by
    rcases hx.1.eq_or_lt with h | h
    · rw [← h]; simp only [hG, hP1ξ, hτ1ξ]; positivity
    · exact mul_pos (hP1pos x h) (hτ1pos x h)
  set V : Set ℝ := ball xiStar ρ ∩ G ⁻¹' Ioi 0 with hV
  have hVo : IsOpen V := hGc.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_Ioi
  have hVK : Icc xiStar (xiStar + ρ / 2) ⊆ V := by
    intro x hx
    refine ⟨?_, hGpos x ⟨hx.1, by linarith only [hx.2, hρ0]⟩⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith only [hx.1, hx.2, hρ0]
  have hhc : ContDiffOn ℝ 1 (fun x => N2 x / G x) V :=
    (hN2c.mono inter_subset_left).div (hGc.mono inter_subset_left) (fun x hx => (show 0 < G x from hx.2).ne')
  obtain ⟨K, hK⟩ := bdd_of_contDiffOn hVo hhc hVK
  refine ⟨ρ / 2, max K 0, by positivity, le_max_right _ _, fun x hx => ?_⟩
  have hxK : x ∈ Icc xiStar (xiStar + ρ / 2) := ⟨hx.1.le, hx.2⟩
  have hnhds : Ioo xiStar (xiStar + ρ) ∈ 𝓝 x := Ioo_mem_nhds hx.1 (by linarith only [hx.2, hρ0])
  have heq : tipD =ᶠ[𝓝 x] fun x => N2 x / G x := by
    filter_upwards [hnhds] with y hy
    have hy0 : 0 < y - xiStar := by linarith only [hy.1]
    have hτy := hτ1pos y hy.1
    have hPy := hP1pos y hy.1
    have hPne : P y ≠ 0 := by rw [eP y]; positivity
    have hτne : langerTau y ≠ 0 := by rw [eτ y]; positivity
    have h1 : tipD y = N y / (P y * langerTau y) := by
      have e : tipD y = 2 * π * Real.cosh (π * y) / P y - 1 / langerTau y := rfl
      rw [e]
      simp only [hNdef]
      field_simp
    rw [h1, eN y, eP y, eτ y]
    simp only [hG]
    field_simp
  have hdev := heq.deriv_eq
  have hb := hK x hxK
  refine ⟨?_, ?_⟩
  · rw [heq.eq_of_nhds]; exact hb.1.trans (le_max_left _ _)
  · rw [hdev]; exact hb.2.trans (le_max_left _ _)


/-- The tip exponent `E(c, x) = ε_tip(c, x) - |a_1| λ/(κ τ(x))` of `G_geo^full`. -/
noncomputable def tipE (c x : ℝ) : ℝ := epsTip c x - |airyZero 1| * lam c / (kappaComb * langerTau x)

/-- **Size of the tip exponent**: uniformly in `c > 0`, `|E| ≤ K λ` and `|∂_x E| ≤ K λ` on `(ξ_*, ξ_* + r₀]`
(no `1/τ` blow-up: the Hadamard counterterm cancels the `y^{-2}` pole of `ε_tip`). -/
theorem tip_E_bound : ∃ r0 K : ℝ, 0 < r0 ∧ 0 ≤ K ∧ ∀ c : ℝ, 0 < c → ∀ x ∈ Ioc xiStar (xiStar + r0),
    |tipE c x| ≤ K * lam c ∧ |deriv (tipE c) x| ≤ K * lam c := by
  obtain ⟨r0, K0, hr0, hK0, hb⟩ := tipD_bound
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  refine ⟨r0, |airyZero 1| / kappaComb * K0, hr0, by positivity, fun c hc x hx => ?_⟩
  have hl : 0 < lam c := by unfold lam lambdaComb; exact Real.rpow_pos_of_pos (mul_pos kTip_pos hc) _
  have heq : tipE c =ᶠ[𝓝 x] fun y => |airyZero 1| * lam c / kappaComb * tipD y := by
    filter_upwards [Ioi_mem_nhds hx.1] with y hy
    exact tipE_eq hc hy
  obtain ⟨h1, h2⟩ := hb x hx
  have hcoef : 0 ≤ |airyZero 1| * lam c / kappaComb := by positivity
  have hrw : |airyZero 1| * lam c / kappaComb * K0 = |airyZero 1| / kappaComb * K0 * lam c := by ring
  refine ⟨?_, ?_⟩
  · rw [heq.eq_of_nhds, abs_mul, abs_of_nonneg hcoef, ← hrw]
    exact mul_le_mul_of_nonneg_left h1 hcoef
  · rw [heq.deriv_eq, deriv_const_mul_field, abs_mul, abs_of_nonneg hcoef, ← hrw]
    exact mul_le_mul_of_nonneg_left h2 hcoef

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.tip_E_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_E_bound


/-- `y(x)²` is the restriction to `x ≥ ξ_*` of a function smooth on all of `ℝ`, vanishing at `ξ_*` with simple zero
(slope `π/(2√2)`): the slit coordinate is `y = (x-ξ_*)^{1/2} · analytic`, so odd in `y` means half-integer in `τ`. -/
theorem yOfX_sq_smooth : ∃ Q : ℝ → ℝ, ContDiff ℝ 3 Q ∧ (∀ x, xiStar ≤ x → yOfX x ^ 2 = Q x) ∧ Q xiStar = 0 ∧
    HasDerivAt Q (π / (2 * √2)) xiStar := by
  have hs2 : 0 < √2 := by positivity
  have hu : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcosh : Real.cosh (π * xiStar) = √2 := cosh_pi_xiStar
  have hsinh : Real.sinh (π * xiStar) = 1 := sinh_pi_mul_xiStar
  have hcd : ContDiff ℝ 3 (fun x : ℝ => Real.cosh (π * x)) :=
    Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)
  have hpos : ∀ x : ℝ, Real.cosh (π * x) + √2 ≠ 0 := fun x => by
    have := Real.cosh_pos (π * x); positivity
  refine ⟨fun x => (Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2), ?_, fun x hx => yOfX_sq hx, ?_, ?_⟩
  · exact (hcd.sub contDiff_const).div (hcd.add contDiff_const) hpos
  · simp only [hcosh]; ring
  · have hc1 : HasDerivAt (fun x : ℝ => Real.cosh (π * x)) (Real.sinh (π * xiStar) * π) xiStar := by
      simpa using ((hasDerivAt_id xiStar).const_mul π).cosh
    have := (hc1.sub_const √2).div (hc1.add_const √2) (hpos xiStar)
    convert this using 1
    simp only [hcosh, hsinh]
    field_simp
    ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.yOfX_sq_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms yOfX_sq_smooth

end FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
