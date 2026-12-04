module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedDualR2Base

/-!
# Auxiliary Bounds for the Two-Circle Dual Pairing (`LowerCombinedDualR2Aux`)

Generalises the global bound and global Lipschitz bound for the slit weight
`ω^{(w,Q)}(x) = V₁^{(w,Q)}(x) / Q(e^{-4π x})` (`ctu:weight`, `cts:dual-id`) over any
`prob : FixedWeightProblem`, and re-derives the Virasoro declarations verbatim:

* `fixedWeight_omega_bdd`, `fixedWeight_omega_lip`: global uniform bound on `[ξ_*/2, ∞)` and
  global Lipschitz bound `|gwOmega prob x - gwOmega prob xiStar| ≤ L (x - ξ_*)` on `[ξ_*, ∞)`;
* `virasoroOmega`, `virasoroOmega_bdd`, `virasoroOmega_lip`: Virasoro specializations;
* `virasoroDeltaChart_lip`: `|Δ_c(u) - Δ_c(v)| ≤ C c^{1/3} |u - v|` on the chart interval.
-/

@[expose] public section

open Complex MeasureTheory Metric Set Filter Topology intervalIntegral
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.Upper.Comb

noncomputable section

/-- General fixed-weight global bound `|gwOmega prob x| ≤ M` on `[ξ_*/2, ∞)` (`ctu:weight`). -/
lemma fixedWeight_omega_bdd (prob : FixedWeightProblem) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {x : ℝ}, xiStar / 2 ≤ x → |gwOmega prob x| ≤ M :=
  gwOmega_abs_le prob (half_pos xiStar_pos)

/-- General fixed-weight global Lipschitz bound
`|gwOmega prob x - gwOmega prob xiStar| ≤ L (x - ξ_*)` on `[ξ_*, ∞)` (`ctu:weight`, `cts:dual-id`). -/
lemma fixedWeight_omega_lip (prob : FixedWeightProblem) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {x : ℝ}, xiStar ≤ x →
      |gwOmega prob x - gwOmega prob xiStar| ≤ L * (x - xiStar) := by
  obtain ⟨L0, hL0, hlip⟩ := fixedWeight_phi1_lipschitz prob
  obtain ⟨M, hM, hbdd⟩ := fixedWeight_omega_bdd prob
  have hxi := xiStar_pos
  refine ⟨max L0 (2 * M / xiStar), le_max_of_le_left hL0, fun {x} hx => ?_⟩
  rcases le_total x (2 * xiStar) with h2 | h2
  · exact (hlip hx h2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hx))
  · have h1 := hbdd (by linarith : xiStar / 2 ≤ x)
    have h2' := hbdd (by linarith : xiStar / 2 ≤ xiStar)
    calc |gwOmega prob x - gwOmega prob xiStar|
        ≤ |gwOmega prob x| + |gwOmega prob xiStar| := abs_sub _ _
      _ ≤ 2 * M := by linarith
      _ = (2 * M / xiStar) * xiStar := by field_simp
      _ ≤ (2 * M / xiStar) * (x - xiStar) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ max L0 (2 * M / xiStar) * (x - xiStar) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

/-- The slit weight `ω(x) = V₁(x) / (1 - e^{-4πx})²`. -/
def virasoroOmega (x : ℝ) : ℝ := virasoroV1 x / (1 - Real.exp (-4 * π * x)) ^ 2

lemma virasoroOmega_bdd {x : ℝ} (hx : xiStar / 2 ≤ x) : |virasoroOmega x| ≤ 100 := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hx1 : (1 : ℝ) / 10 ≤ x := by linarith [Bessel.one_fifth_le_xiStar]
  set y : ℝ := 4 * π * x with hy
  have hy1 : 1 ≤ y := by rw [hy]; nlinarith
  set e : ℝ := Real.exp (-4 * π * x) with he
  have hye : -4 * π * x = -y := by rw [hy]; ring
  have he_eq : e = Real.exp (-y) := by rw [he, hye]
  have he0 : 0 < e := Real.exp_pos _
  have hey : e * (1 + y) ≤ 1 := by
    have h1 : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
    rw [he_eq, Real.exp_neg]
    calc (Real.exp y)⁻¹ * (1 + y) ≤ (Real.exp y)⁻¹ * Real.exp y :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Real.exp_pos y).le)
      _ = 1 := inv_mul_cancel₀ (Real.exp_pos y).ne'
  have he_half : e ≤ 1 / 2 := by nlinarith
  have he8 : Real.exp (-8 * π * x) = e ^ 2 := by
    rw [he, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hden : 1 / 4 ≤ (1 - e) ^ 2 := by nlinarith
  have hV : |virasoroV1 x| ≤ 13 := by
    unfold virasoroV1
    rw [he8]
    have hA0 : 0 ≤ 3 / (16 * π * x) * (1 - e) ^ 2 := by positivity
    have hA1 : 3 / (16 * π * x) * (1 - e) ^ 2 ≤ 1 := by
      have h1 : 3 / (16 * π * x) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      have h2 : (1 - e) ^ 2 ≤ 1 := by nlinarith
      calc 3 / (16 * π * x) * (1 - e) ^ 2 ≤ 1 * 1 :=
            mul_le_mul h1 h2 (sq_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have h12πx : 12 * π * x = 3 * y := by rw [hy]; ring
    have h48πx : 48 * π * x = 12 * y := by rw [hy]; ring
    have hB1 : 2 * e * (3 - 12 * π * x) ≤ 6 := by
      rw [h12πx]; nlinarith
    have hB2 : -6 ≤ 2 * e * (3 - 12 * π * x) := by
      rw [h12πx]; nlinarith
    have hC1 : e ^ 2 * (6 - 48 * π * x) ≤ 6 := by
      rw [h48πx]; nlinarith
    have hC2 : -6 ≤ e ^ 2 * (6 - 48 * π * x) := by
      rw [h48πx]; nlinarith
    rw [abs_le]
    constructor <;> nlinarith
  unfold virasoroOmega
  rw [← he, abs_div, abs_of_pos (by linarith : 0 < (1 - e) ^ 2), div_le_iff₀ (by linarith)]
  linarith

lemma virasoroOmega_lip :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {x : ℝ}, xiStar ≤ x →
      |virasoroOmega x - virasoroOmega xiStar| ≤ L * (x - xiStar) := by
  obtain ⟨L, hL, hlip⟩ := fixedWeight_omega_lip virasoroProblem
  refine ⟨L, hL, fun {x} hx => ?_⟩
  have h := hlip hx
  rwa [gwOmega_virasoroProblem, gwOmega_virasoroProblem] at h

/-- `Δ_c` is Lipschitz with constant `C c^{1/3}` on the chart interval `[-A_c², A_c²]`. -/
lemma virasoroDeltaChart_lip :
    ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ {c u v : ℝ}, 0 < c → |u| ≤ virasoroAC c ^ 2 → |v| ≤ virasoroAC c ^ 2 →
      |virasoroDeltaChart c u - virasoroDeltaChart c v| ≤ Cd * c ^ (1 / 3 : ℝ) * |u - v| := by
  refine ⟨ConcreteBootstrap.chartParams.C_dxi, ConcreteBootstrap.chartParams.hCdxi_pos.le, fun {c u v} hc hu hv => ?_⟩
  have hder : ∀ x ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2),
      HasDerivWithinAt (virasoroDeltaChart c)
        (c ^ (1 / 3 : ℝ) * (deriv virasoroXiInf ((x * c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)).re)
        (Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2)) x := fun x hx =>
    (virasoroDeltaChart_hasDerivAt hc (abs_le.mpr hx)).hasDerivWithinAt
  have hbd : ∀ x ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2),
      ‖c ^ (1 / 3 : ℝ) * (deriv virasoroXiInf ((x * c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)).re‖ ≤
        ConcreteBootstrap.chartParams.C_dxi * c ^ (1 / 3 : ℝ) := by
    intro x hx
    have hxb : (((x * c ^ (-(2 / 3 : ℝ)) : ℝ)) : ℂ) ∈ closedBall (0 : ℂ) (2 * virasoroBV ^ 2) := by
      have h1 := virasoro_u_mem_ball hc (u := (x : ℂ))
        (by simpa [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs] using abs_le.mpr hx)
      rwa [show (x : ℂ) * ((c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) = (((x * c ^ (-(2 / 3 : ℝ)) : ℝ)) : ℂ) by
        push_cast; rfl] at h1
    have h2 := ConcreteBootstrap.chartParams.hdxi_bd _ hxb
    have h3 : |(deriv virasoroXiInf ((x * c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)).re| ≤ ConcreteBootstrap.chartParams.C_dxi :=
      (Complex.abs_re_le_norm _).trans h2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hc.le _), mul_comm]
    exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hc.le _)
  have key := (convex_Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hder hbd (abs_le.mp hv |> fun h => ⟨h.1, h.2⟩) (abs_le.mp hu |> fun h => ⟨h.1, h.2⟩)
  simpa only [Real.norm_eq_abs] using key

end

end FormalResearch.ModularBootstrap.FiveTerm

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_omega_bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_omega_bdd

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_omega_lip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_omega_lip
