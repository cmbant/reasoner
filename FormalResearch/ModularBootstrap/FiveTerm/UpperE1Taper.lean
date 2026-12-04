module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Tau

/-!
# FIVE-U package E1, `τ̂` is bi-Lipschitz away from the tip (inputs of the taper bound, Lemma C11 (1))

On `ξ_* < x ≤ ξ_* + 1` the Langer slope satisfies `4/5 ≤ τ' ≤ T_1`, and the tip-chart term
`ψ(x) = δφ_δ(x)/(3π k_tip √τ(x))` of `τ̂ = τ + ψ/c` has `|ψ'| ≤ K_1/(x - ξ_*)`.  Hence `τ̂' ≥ 1/2` on
`[ξ_* + (10/3) K_1/c, ξ_* + 1]` and `(y - x)/2 ≤ τ̂(y) - τ̂(x)` there (`tauHat_lip_below`).  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

/-- `T_1 = (1 + C_1)(3 k_tip + 4/3)/(3 k_tip)`. -/
noncomputable def T1 : ℝ := (1 + c1K0) * (3 * kTip + 4 / 3) / (3 * kTip)

lemma T1_pos : 0 < T1 := by
  have := kTip_pos; have := c1K0_pos; unfold T1; positivity

lemma langerTau_deriv_le {x : ℝ} (hx : xiStar < x) (hr : x - xiStar ≤ 1) : deriv langerTau x ≤ T1 := by
  have hk := kTip_pos
  have hC := c1K0_pos
  have hr0 : 0 < x - xiStar := sub_pos.mpr hx
  set r := x - xiStar with hrdef
  have hs0 : 0 < √r := Real.sqrt_pos.mpr hr0
  have hss : √r * √r = r := Real.mul_self_sqrt hr0.le
  have hτ := langerTau_le_lin hx.le hr
  have hρ : rhoU x ≤ (3 * kTip + 4 / 3) * √r := rhoU_le_sqrt hx.le hr
  have hN : kTip * (r * √r) ≤ cumulN x := by
    have := (cumulN_bounds (r := r) hr0.le).1
    rw [hrdef, add_sub_cancel, rpow_three_halves' (by linarith)] at this
    exact this
  have hN0 : 0 < cumulN x := cumulN_pos hx
  have hG : langerG x ≤ (3 * kTip + 4 / 3) / (3 * kTip * r) := by
    unfold langerG
    have hpos : 0 < 3 * (kTip * (r * √r)) := by positivity
    have e1 : rhoU x / (3 * cumulN x) ≤ rhoU x / (3 * (kTip * (r * √r))) :=
      div_le_div_of_nonneg_left (rhoU_nonneg x) hpos (by linarith)
    have e2 : rhoU x / (3 * (kTip * (r * √r))) ≤ (3 * kTip + 4 / 3) * √r / (3 * (kTip * (r * √r))) :=
      div_le_div_of_nonneg_right hρ hpos.le
    have e3 : (3 * kTip + 4 / 3) * √r / (3 * (kTip * (r * √r))) = (3 * kTip + 4 / 3) / (3 * kTip * r) := by
      field_simp
    linarith
  rw [deriv_langerTau_eq hx]
  have hτ0 := langerTau_pos_of_gt hx
  have hG0 : 0 ≤ langerG x := by
    unfold langerG; have := rhoU_nonneg x; have := cumulN_pos hx; positivity
  calc langerTau x * langerG x ≤ ((1 + c1K0) * r) * ((3 * kTip + 4 / 3) / (3 * kTip * r)) :=
        mul_le_mul hτ hG hG0 (by positivity)
    _ = T1 := by unfold T1; field_simp

/-- The derivative of `τ̂` at a point of `(ξ_*, ∞)`, over `D : OuterTipDatum`. -/
lemma hasDerivAt_tauHatOf (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) {x : ℝ} (hx : xiStar < x) :
    HasDerivAt (tauHatOf D P c)
      (deriv langerTau x + c⁻¹ *
        ((deriv (D.dphi (delta P c)) x * (3 * π * kTip * √(langerTau x)) -
            D.dphi (delta P c) x * (3 * π * kTip * (deriv langerTau x / (2 * √(langerTau x))))) /
          (3 * π * kTip * √(langerTau x)) ^ 2)) x := by
  have hk := kTip_pos
  have hpi := Real.pi_pos
  have hτ0 := langerTau_pos_of_gt hx
  have hτd : HasDerivAt langerTau (deriv langerTau x) x := by
    have : DifferentiableAt ℝ langerTau x :=
      ((contDiffOn_langerTau 1).differentiableOn (by norm_num)).differentiableAt
        (Ioi_mem_nhds (xiStar_pos.trans hx))
    exact this.hasDerivAt
  have hsq : HasDerivAt (fun y => √(langerTau y)) (deriv langerTau x / (2 * √(langerTau x))) x :=
    hτd.sqrt hτ0.ne'
  have hg : HasDerivAt (fun y => 3 * π * kTip * √(langerTau y))
      (3 * π * kTip * (deriv langerTau x / (2 * √(langerTau x)))) x := hsq.const_mul _
  have hs0 : 0 < √(langerTau x) := Real.sqrt_pos.mpr hτ0
  have hq := (hasDerivAt_dphiOf D.toOuterStripDatum (δ := delta P c) hx).div hg (by positivity)
  have hf := hτd.add (hq.const_mul c⁻¹)
  have heq : tauHatOf D P c =ᶠ[𝓝 x] fun y => langerTau y + c⁻¹ *
      (D.dphi (delta P c) y / (3 * π * kTip * √(langerTau y))) :=
    (show ∀ᶠ y in 𝓝 x, xiStar < y from Ioi_mem_nhds hx).mono fun y hy => tauHatOf_eq D P c hy
  exact hf.congr_of_eventuallyEq heq

lemma hasDerivAt_tauHat (P : CutoffParams) (c : ℝ) {x : ℝ} (hx : xiStar < x) :
    HasDerivAt (tauHat P c)
      (deriv langerTau x + c⁻¹ *
        ((deriv (dphi (delta P c)) x * (3 * π * kTip * √(langerTau x)) -
            dphi (delta P c) x * (3 * π * kTip * (deriv langerTau x / (2 * √(langerTau x))))) /
          (3 * π * kTip * √(langerTau x)) ^ 2)) x :=
  (hasDerivAt_tauHatOf virasoroOuterTipDatum P c hx).congr_of_eventuallyEq
    ((show ∀ᶠ y in 𝓝 x, xiStar < y from Ioi_mem_nhds hx).mono fun _ hy =>
      (tauHatOf_virasoro P c hy.le).symm)

lemma abs_split {D' D g g' : ℝ} (hg : 0 < g) (hg' : 0 ≤ g') :
    |(D' * g - D * g') / g ^ 2| ≤ |D'| / g + |D| * g' / g ^ 2 := by
  have : (D' * g - D * g') / g ^ 2 = D' / g - D * g' / g ^ 2 := by field_simp
  rw [this]
  calc |D' / g - D * g' / g ^ 2| ≤ |D' / g| + |D * g' / g ^ 2| := abs_sub _ _
    _ = |D'| / g + |D| * g' / g ^ 2 := by
        rw [abs_div, abs_div, abs_mul, abs_of_pos hg, abs_of_nonneg hg', abs_of_pos (by positivity : 0 < g ^ 2)]

/-- `|ψ'| ≤ K_1/r` for the tip-chart term `ψ = δφ_δ/(3π k_tip √τ)`, `0 < r = x - ξ_* ≤ 1`, for any `E : OuterStripDatum`. -/
lemma psiOf_deriv_bound (E : OuterStripDatum) : ∃ K1 : ℝ, 0 < K1 ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ x : ℝ, xiStar < x → x - xiStar ≤ 1 →
    |(deriv (E.dphi δ) x * (3 * π * kTip * √(langerTau x)) -
        E.dphi δ x * (3 * π * kTip * (deriv langerTau x / (2 * √(langerTau x))))) /
      (3 * π * kTip * √(langerTau x)) ^ 2| ≤ K1 / (x - xiStar) := by
  obtain ⟨C1, hC1, hs1⟩ := dphiOf_abs_le_sqrt E
  obtain ⟨C4, hC4, h4⟩ := outerS4aOf E
  have hk := kTip_pos
  have hpi := Real.pi_pos
  have hT1 := T1_pos
  refine ⟨(2 * C4 + 4 * C1 * T1) / (3 * π * kTip), by positivity, fun δ hδ0 hδ1 x hx hr => ?_⟩
  have hr0 : 0 < x - xiStar := sub_pos.mpr hx
  set r := x - xiStar with hrdef
  have hs0 : 0 < √r := Real.sqrt_pos.mpr hr0
  have hss : √r * √r = r := Real.mul_self_sqrt hr0.le
  have hτ0 := langerTau_pos_of_gt hx
  have hτr := langerTau_ge_lin hx.le
  have hτ'0 : 0 < deriv langerTau x := deriv_langerTau_pos (xiStar_pos.trans hx)
  have hτ'1 := langerTau_deriv_le hx hr
  set τ := langerTau x with hτ
  set τ' := deriv langerTau x with hτ'
  set t := √τ with ht
  have ht0 : 0 < t := Real.sqrt_pos.mpr hτ0
  have hts : √r / 2 ≤ t := by
    rw [ht]
    apply Real.le_sqrt_of_sq_le
    have : (√r / 2) ^ 2 = r / 4 := by rw [div_pow, Real.sq_sqrt hr0.le]; norm_num
    rw [this]; linarith
  set g := 3 * π * kTip * t with hg
  have hg0 : 0 < g := by positivity
  set g' := 3 * π * kTip * (τ' / (2 * t)) with hg'
  have hg'0 : 0 ≤ g' := by positivity
  set D := E.dphi δ x with hD
  set D' := deriv (E.dphi δ) x with hD'
  have hD1 : |D| ≤ C1 * √r := hs1 δ x hδ0.le (by linarith) hx
  have hD'1 : |D'| ≤ C4 / √r := by
    have := (h4 δ hδ0 hδ1 x hx).1
    rw [min_eq_left hr, rpow_neg_half r hr0] at this
    have hE : Real.exp (-(E.decayRateX * x)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have : 0 < x := xiStar_pos.trans hx
      have := E.hDecayRateX_pos
      nlinarith
    calc |D'| ≤ C4 * (1 / √r) * Real.exp (-(E.decayRateX * x)) := this
      _ ≤ C4 * (1 / √r) * 1 := mul_le_mul_of_nonneg_left hE (by positivity)
      _ = C4 / √r := by ring
  have hgl : 3 * π * kTip * (√r / 2) ≤ g := by
    rw [hg]; exact mul_le_mul_of_nonneg_left hts (by positivity)
  -- first part
  have h1 : |D'| / g ≤ 2 * C4 / (3 * π * kTip) / r := by
    have a1 : |D'| / g ≤ (C4 / √r) / g := div_le_div_of_nonneg_right hD'1 hg0.le
    have a2 : (C4 / √r) / g ≤ (C4 / √r) / (3 * π * kTip * (√r / 2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hgl
    have a3 : (C4 / √r) / (3 * π * kTip * (√r / 2)) = 2 * C4 / (3 * π * kTip) / r := by
      field_simp
      nlinarith [hss]
    linarith
  -- second part
  have h2 : |D| * g' / g ^ 2 ≤ 4 * C1 * T1 / (3 * π * kTip) / r := by
    have b0 : |D| * g' / g ^ 2 = |D| * τ' / (6 * π * kTip * t ^ 3) := by
      rw [hg', hg]; field_simp; ring
    rw [b0]
    have b1 : |D| * τ' ≤ C1 * √r * T1 := mul_le_mul hD1 hτ'1 hτ'0.le (by positivity)
    have b2 : 6 * π * kTip * (r * √r / 8) ≤ 6 * π * kTip * t ^ 3 := by
      have : r * √r / 8 = (√r / 2) ^ 3 := by
        calc r * √r / 8 = (√r * √r) * √r / 8 := by rw [hss]
          _ = (√r / 2) ^ 3 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hts 3) (by positivity)
    calc |D| * τ' / (6 * π * kTip * t ^ 3) ≤ C1 * √r * T1 / (6 * π * kTip * (r * √r / 8)) :=
          div_le_div₀ (by positivity) b1 (by positivity) b2
      _ = 4 * C1 * T1 / (3 * π * kTip) / r := by field_simp; ring
  have hrr : (2 * C4 + 4 * C1 * T1) / (3 * π * kTip) / r =
      2 * C4 / (3 * π * kTip) / r + 4 * C1 * T1 / (3 * π * kTip) / r := by ring
  have hsplit : |(D' * g - D * g') / g ^ 2| ≤ |D'| / g + |D| * g' / g ^ 2 := abs_split hg0 hg'0
  calc |(D' * g - D * g') / g ^ 2| ≤ |D'| / g + |D| * g' / g ^ 2 := hsplit
    _ ≤ _ := by rw [hrr]; linarith

lemma psi_deriv_bound : ∃ K1 : ℝ, 0 < K1 ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ x : ℝ, xiStar < x → x - xiStar ≤ 1 →
    |(deriv (dphi δ) x * (3 * π * kTip * √(langerTau x)) -
        dphi δ x * (3 * π * kTip * (deriv langerTau x / (2 * √(langerTau x))))) /
      (3 * π * kTip * √(langerTau x)) ^ 2| ≤ K1 / (x - xiStar) :=
  psiOf_deriv_bound virasoroOuterStripDatum

/-- `τ̂' ≥ 1/2` on `[ξ_* + (10/3) K_1/c, ξ_* + 1]`: `(y - x)/2 ≤ τ̂(y) - τ̂(x)` there, over `D : OuterTipDatum`. -/
theorem tauHatOf_lip_below (D : OuterTipDatum) (P : CutoffParams) : ∃ K c1 : ℝ, 0 < K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x y : ℝ,
    xiStar + K / c ≤ x → x ≤ y → y ≤ xiStar + 1 → (y - x) / 2 ≤ tauHatOf D P c y - tauHatOf D P c x := by
  obtain ⟨K1, hK1, hψ⟩ := psiOf_deriv_bound D.toOuterStripDatum
  refine ⟨10 / 3 * K1, max ((16 * P.Kδ) ^ 2 + 1) (10 / 3 * K1 + 1), by positivity,
    le_trans (by nlinarith [sq_nonneg (16 * P.Kδ), P.Kδ_pos]) (le_max_left _ _), fun c hc x y hx hxy hy => ?_⟩
  have hcK : (16 * P.Kδ) ^ 2 + 1 ≤ c := (le_max_left _ _).trans hc
  have hcK1 : 10 / 3 * K1 + 1 ≤ c := (le_max_right _ _).trans hc
  have hKd := P.Kδ_pos
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P hc1'
  have hδ1 := delta_lt_quarter P hcK
  have hxs : xiStar < x := by
    have : 0 < 10 / 3 * K1 / c := by positivity
    linarith
  set W : Set ℝ := Icc (xiStar + 10 / 3 * K1 / c) (xiStar + 1) with hW
  have hconv : Convex ℝ W := convex_Icc _ _
  have hcont : ContinuousOn (tauHatOf D P c) W :=
    (continuousOn_tauHatOf D P c).mono (fun z hz => by
      have : 0 < 10 / 3 * K1 / c := by positivity
      exact lt_of_lt_of_le (by linarith) hz.1)
  have hderiv : ∀ z ∈ interior W, 1 / 2 ≤ deriv (tauHatOf D P c) z := by
    intro z hz
    rw [hW, interior_Icc] at hz
    have hzs : xiStar < z := by
      have : 0 < 10 / 3 * K1 / c := by positivity
      linarith [hz.1]
    have hr1 : z - xiStar ≤ 1 := by linarith [hz.2]
    have hr0 : 0 < z - xiStar := sub_pos.mpr hzs
    have hd := hasDerivAt_tauHatOf D P c hzs
    rw [hd.deriv]
    have h1 := langerTau_deriv_ge hzs.le
    have h2 := hψ (delta P c) hδ0 hδ1 z hzs hr1
    have h3 := (abs_le.mp h2).1
    have h4 : K1 / (z - xiStar) ≤ 3 / 10 * c := by
      rw [div_le_iff₀ hr0]
      have : 10 / 3 * K1 / c ≤ z - xiStar := by linarith [hz.1]
      rw [div_le_iff₀ hc0] at this
      nlinarith
    have h5 : c⁻¹ * (-(K1 / (z - xiStar))) ≥ -(3 / 10) := by
      have : -(K1 / (z - xiStar)) ≥ -(3 / 10 * c) := by linarith
      calc c⁻¹ * (-(K1 / (z - xiStar))) ≥ c⁻¹ * (-(3 / 10 * c)) :=
            mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hc0.le)
        _ = -(3 / 10) := by field_simp
    have h6 : c⁻¹ * (-(K1 / (z - xiStar))) ≤ c⁻¹ * ((deriv (D.dphi (delta P c)) z * (3 * π * kTip * √(langerTau z)) -
        D.dphi (delta P c) z * (3 * π * kTip * (deriv langerTau z / (2 * √(langerTau z))))) /
        (3 * π * kTip * √(langerTau z)) ^ 2) := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hc0.le)
    linarith
  have h := hconv.mul_sub_le_image_sub_of_le_deriv hcont (by
      rw [hW, interior_Icc]
      intro z hz
      have hzs : xiStar < z := by
        have : 0 < 10 / 3 * K1 / c := by positivity
        linarith [hz.1]
      exact (hasDerivAt_tauHatOf D P c hzs).differentiableAt.differentiableWithinAt) hderiv x
    ⟨hx, hxy.trans hy⟩ y ⟨hx.trans hxy, hy⟩ hxy
  linarith

/-- Virasoro instance of `tauHatOf_lip_below`. -/
theorem tauHat_lip_below (P : CutoffParams) : ∃ K c1 : ℝ, 0 < K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x y : ℝ,
    xiStar + K / c ≤ x → x ≤ y → y ≤ xiStar + 1 → (y - x) / 2 ≤ tauHat P c y - tauHat P c x := by
  obtain ⟨K, c1, hK, hc1, h⟩ := tauHatOf_lip_below virasoroOuterTipDatum P
  refine ⟨K, c1, hK, hc1, fun c hc x y hx hxy hy => ?_⟩
  have hc0 : 0 < c := by linarith
  have hxs : xiStar ≤ x := by
    have : 0 < K / c := by positivity
    linarith
  rw [← tauHatOf_virasoro P c hxs, ← tauHatOf_virasoro P c (hxs.trans hxy)]
  exact h c hc x y hx hxy hy

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.tauHatOf_lip_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHatOf_lip_below

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.tauHat_lip_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_lip_below

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
