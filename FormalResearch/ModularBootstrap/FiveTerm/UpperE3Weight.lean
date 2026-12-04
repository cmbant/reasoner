module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerBoasFreezeCoord
public import FormalResearch.ModularBootstrap.Upper.Saddle.EdgeNormalForm

/-!
# Explicit weight and phase of the band integral (`E3`, third clause)

On the edge ray: `v_x = (3/4) ρ_U(x)`, `F'(v_x) = (4/3)/ρ_U'(x)`, `v_x' = (3/4) ρ_U'(x)`; `Ω(x) = 2π c N(x) - π/2` has
`Ω' = π c ρ_U`, `Ω'' = π c ρ_U'`.  The real weight is `ρ̃ = Q √(ρ_U') / π`, `Q = (1 - e^{-4πx})²`.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.Upper.Saddle FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.FiveTerm

lemma edgeV_eq_rhoU {x : ℝ} (hx : xiStar ≤ x) : edgeV x = 3 / 4 * rhoU x := by
  rw [rhoU_eq_of_ge hx]
  unfold edgeV arccoshR Real.arcosh
  field_simp

lemma hasDerivAt_edgeV {x : ℝ} (hx : xiStar < x) : HasDerivAt edgeV (3 / 4 * rhoUDeriv x) x := by
  have h := (hasDerivAt_rhoU hx).const_mul (3 / 4 : ℝ)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact edgeV_eq_rhoU ht.le

/-- `F'(v_x) = (4/3)/ρ_U'(x)`. -/
lemma edgeF'_edgeV_eq {x : ℝ} (hx : xiStar < x) : edgeF' (edgeV x) = (4 / 3) / rhoUDeriv x := by
  have hs : 1 < Real.sinh (π * x) := by
    rw [← sinh_pi_mul_xiStar]; exact Real.sinh_lt_sinh.mpr (by nlinarith [Real.pi_pos])
  have hpi := Real.pi_pos
  have hpos : 0 < Real.sinh (π * x) ^ 2 - 1 := by nlinarith
  have hch : Real.cosh (π * x) ^ 2 = Real.sinh (π * x) ^ 2 + 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (π * x)]
  have h1 : Real.cosh (π * edgeV x) = Real.sinh (π * x) := by
    unfold edgeV
    rw [mul_div_cancel₀ _ hpi.ne']
    exact Real.cosh_arcosh hs.le
  have h2 : Real.sinh (π * edgeV x) = √(Real.sinh (π * x) ^ 2 - 1) := by
    unfold edgeV
    rw [mul_div_cancel₀ _ hpi.ne']
    exact Real.sinh_arcosh hs.le
  have hsq : 0 < √(Real.sinh (π * x) ^ 2 - 1) := Real.sqrt_pos.mpr hpos
  have hcs : √(1 + Real.sinh (π * x) ^ 2) = Real.cosh (π * x) := by
    rw [add_comm, ← hch]; exact Real.sqrt_sq (Real.cosh_pos _).le
  unfold edgeF' rhoUDeriv
  rw [h1, h2, hcs]
  have := Real.cosh_pos (π * x)
  field_simp

lemma rhoU_le {x : ℝ} (hx : xiStar ≤ x) : rhoU x ≤ 4 / 3 * x := by
  have hpi := Real.pi_pos
  rw [rhoU_eq_of_ge hx]
  set y := Real.sinh (π * x) with hy
  have hy1 : 1 ≤ y := by
    rw [hy, ← sinh_pi_mul_xiStar]; exact Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hx hpi.le)
  have h1 : √(y ^ 2 - 1) ≤ y := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have h2 : y + √(y ^ 2 - 1) ≤ Real.exp (π * x) := by
    have : 2 * y ≤ Real.exp (π * x) := by
      rw [hy, Real.sinh_eq]
      have : 0 ≤ Real.exp (-(π * x)) := (Real.exp_pos _).le
      linarith
    linarith
  have hpos : 0 < y + √(y ^ 2 - 1) := by positivity
  have h3 : arccoshR y ≤ π * x := by
    unfold arccoshR
    calc Real.log (y + √(y ^ 2 - 1)) ≤ Real.log (Real.exp (π * x)) := Real.log_le_log hpos h2
      _ = π * x := Real.log_exp _
  calc 4 / (3 * π) * arccoshR y ≤ 4 / (3 * π) * (π * x) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 4 / 3 * x := by field_simp

/-- Generic real band weight `ρ̃_A(x) = A(x) √(ρ_U'(x)) / π` (`cts:SDV-upper`, `ctu:V-exp`). -/
noncomputable def rhoTOf (A : ℝ → ℝ) (x : ℝ) : ℝ := A x * √(rhoUDeriv x) / π

/-- Derivative of `rhoTOf A` when `HasDerivAt A (A' x) x`. -/
noncomputable def rhoTOf' (A A' : ℝ → ℝ) (x : ℝ) : ℝ :=
  (A' x * √(rhoUDeriv x) + A x * (rhoUDeriv2 x / (2 * √(rhoUDeriv x)))) / π

lemma hasDerivAt_rhoTOf {A A' : ℝ → ℝ} {x : ℝ} (hx : xiStar < x) (hA : HasDerivAt A (A' x) x) :
    HasDerivAt (rhoTOf A) (rhoTOf' A A' x) x := by
  have hD : 0 < rhoUDeriv x := lt_trans (by norm_num) (rhoUDeriv_ge hx)
  have hS := (hasDerivAt_rhoUDeriv hx).sqrt hD.ne'
  have := (hA.mul hS).div_const π
  refine this.congr_deriv ?_
  unfold rhoTOf'
  ring

/-- Uniform bounds on `rhoTOf A` and `rhoTOf' A A'` on `[ξ_* + r, ∞)` for any bounded amplitude `A`
with `|A(x)| ≤ MA` and `|A'(x)| ≤ MAp` there (`cts:SDV-upper`, `ctu:V-exp`). -/
lemma rhoTOf_bounds {A A' : ℝ → ℝ} {r MA MAp : ℝ} (hr : 0 < r) (hMA : 0 ≤ MA) (hMAp : 0 ≤ MAp)
    (hA : ∀ x : ℝ, xiStar + r ≤ x → |A x| ≤ MA ∧ |A' x| ≤ MAp) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, xiStar + r ≤ x → |rhoTOf A x| ≤ K ∧ |rhoTOf' A A' x| ≤ K * (1 + x) := by
  obtain ⟨Cρ, hCρ, hCρb⟩ := rhoU_deriv_ratio_bounds
  have hpi := Real.pi_pos
  set Dr := rhoUDeriv (xiStar + r) with hDr
  have hDr0 : 4 / 3 < Dr := rhoUDeriv_ge (by linarith)
  set C2 : ℝ := MA * (Cρ * (4 / 3) / r ^ 2 / (2 * √(4 / 3))) with hC2
  have hC20 : 0 ≤ C2 := by positivity
  refine ⟨(MAp * √Dr + C2) / π + MA * √Dr / π + 1, by positivity, ?_⟩
  intro x hx
  have hxs : xiStar < x := by linarith
  have hx0 : 0 ≤ x := (lt_trans xiStar_pos hxs).le
  have hDx : rhoUDeriv x ≤ Dr :=
    rhoUDeriv_strictAntiOn.antitoneOn (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr hxs) hx
  have hDx0 : 4 / 3 < rhoUDeriv x := rhoUDeriv_ge hxs
  have hsq1 : √(4 / 3 : ℝ) ≤ √(rhoUDeriv x) := Real.sqrt_le_sqrt hDx0.le
  have hsq2 : √(rhoUDeriv x) ≤ √Dr := Real.sqrt_le_sqrt hDx
  obtain ⟨hAx, hApx⟩ := hA x hx
  have hD2 := (hCρb hxs).2
  have hru := rhoU_le hxs.le
  have hdx : |rhoUDeriv2 x| ≤ Cρ * (4 / 3) * (1 + x) / r ^ 2 := by
    have hxr : r ≤ x - xiStar := by linarith
    have h1 : 0 < r ^ 2 := by positivity
    have h2 : r ^ 2 ≤ (x - xiStar) ^ 2 := by nlinarith
    have h3 : |rhoUDeriv2 x| * r ^ 2 ≤ Cρ * (4 / 3 * x) := by
      calc |rhoUDeriv2 x| * r ^ 2 ≤ |rhoUDeriv2 x| * (x - xiStar) ^ 2 :=
            mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ ≤ Cρ * rhoU x := hD2
        _ ≤ Cρ * (4 / 3 * x) := mul_le_mul_of_nonneg_left hru hCρ.le
    rw [le_div_iff₀ h1]
    nlinarith
  constructor
  · unfold rhoTOf
    rw [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hpi]
    have h1 : |A x| * √(rhoUDeriv x) ≤ MA * √Dr :=
      mul_le_mul hAx hsq2 (Real.sqrt_nonneg _) hMA
    have h4 : |A x| * √(rhoUDeriv x) / π ≤ MA * √Dr / π :=
      div_le_div_of_nonneg_right h1 hpi.le
    have h6 : 0 ≤ (MAp * √Dr + C2) / π := by positivity
    linarith
  · unfold rhoTOf'
    have hT1 : |A' x * √(rhoUDeriv x)| ≤ MAp * √Dr := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul hApx hsq2 (Real.sqrt_nonneg _) hMAp
    have hT2 : |A x * (rhoUDeriv2 x / (2 * √(rhoUDeriv x)))| ≤ C2 * (1 + x) := by
      rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * √(rhoUDeriv x))]
      have hden : 2 * √(4 / 3 : ℝ) ≤ 2 * √(rhoUDeriv x) := by linarith
      calc |A x| * (|rhoUDeriv2 x| / (2 * √(rhoUDeriv x)))
          ≤ MA * (|rhoUDeriv2 x| / (2 * √(rhoUDeriv x))) :=
            mul_le_mul_of_nonneg_right hAx (by positivity)
        _ ≤ MA * (|rhoUDeriv2 x| / (2 * √(4 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden) hMA
        _ ≤ MA * ((Cρ * (4 / 3) * (1 + x) / r ^ 2) / (2 * √(4 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdx (by positivity)) hMA
        _ = C2 * (1 + x) := by rw [hC2]; ring
    rw [abs_div, abs_of_pos hpi]
    have hsum : |A' x * √(rhoUDeriv x) + A x * (rhoUDeriv2 x / (2 * √(rhoUDeriv x)))| ≤
        MAp * √Dr + C2 * (1 + x) := (abs_add_le _ _).trans (add_le_add hT1 hT2)
    have hDr0' : 0 ≤ √Dr := Real.sqrt_nonneg _
    calc _ ≤ (MAp * √Dr + C2 * (1 + x)) / π := div_le_div_of_nonneg_right hsum hpi.le
      _ ≤ ((MAp * √Dr + C2) / π + MA * √Dr / π + 1) * (1 + x) := by
          rw [div_le_iff₀ hpi]
          have h1 : (MAp * √Dr + C2) / π * π = MAp * √Dr + C2 := by field_simp
          have h2 : MA * √Dr / π * π = MA * √Dr := by field_simp
          nlinarith [mul_nonneg (mul_nonneg hMAp hDr0') hx0, mul_nonneg hC20 hx0, mul_nonneg hpi.le hx0,
            mul_nonneg (mul_nonneg hMA hDr0') hx0, mul_nonneg hMA hDr0']

/-- `Q(x) = (1 - e^{-4πx})²`. -/
noncomputable def Qfun (x : ℝ) : ℝ := (1 - Real.exp (-(4 * π * x))) ^ 2

/-- The real weight `ρ̃ = Q √(ρ_U') / π` and its derivative. -/
noncomputable def rhoT (x : ℝ) : ℝ := Qfun x * √(rhoUDeriv x) / π

noncomputable def rhoT' (x : ℝ) : ℝ :=
  (8 * π * (1 - Real.exp (-(4 * π * x))) * Real.exp (-(4 * π * x)) * √(rhoUDeriv x) +
    Qfun x * (rhoUDeriv2 x / (2 * √(rhoUDeriv x)))) / π

lemma hasDerivAt_rhoT {x : ℝ} (hx : xiStar < x) : HasDerivAt rhoT (rhoT' x) x := by
  have hQ : HasDerivAt Qfun (8 * π * (1 - Real.exp (-(4 * π * x))) * Real.exp (-(4 * π * x))) x := by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-(4 * π * t))) (Real.exp (-(4 * π * x)) * (-(4 * π))) x := by
      have := ((hasDerivAt_id x).const_mul (4 * π)).neg
      simpa using this.exp
    have h2 := ((h1.const_sub 1).pow 2)
    refine h2.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  exact hasDerivAt_rhoTOf (A := Qfun)
    (A' := fun t => 8 * π * (1 - Real.exp (-(4 * π * t))) * Real.exp (-(4 * π * t))) hx hQ

lemma rhoT_bounds {r : ℝ} (hr : 0 < r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, xiStar + r ≤ x → |rhoT x| ≤ K ∧ |rhoT' x| ≤ K * (1 + x) := by
  refine rhoTOf_bounds (A := Qfun)
    (A' := fun t => 8 * π * (1 - Real.exp (-(4 * π * t))) * Real.exp (-(4 * π * t)))
    (MA := 1) (MAp := 8 * π) hr zero_le_one (by positivity) fun x hx => ?_
  have hx0 : 0 < x := lt_trans xiStar_pos (by linarith)
  have hex : Real.exp (-(4 * π * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hex0 : 0 < Real.exp (-(4 * π * x)) := Real.exp_pos _
  refine ⟨?_, ?_⟩
  · rw [abs_of_nonneg (sq_nonneg _)]; unfold Qfun; nlinarith
  · have h1e : 0 ≤ 1 - Real.exp (-(4 * π * x)) := by linarith
    rw [abs_of_nonneg (by positivity)]
    have : (1 - Real.exp (-(4 * π * x))) * Real.exp (-(4 * π * x)) ≤ 1 := by nlinarith
    nlinarith [Real.pi_pos]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE3.rhoTOf_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rhoTOf_bounds

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
