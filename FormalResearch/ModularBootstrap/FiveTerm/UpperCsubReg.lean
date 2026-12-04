module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperTauReg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCsubSecant

/-!
# `ECsubReg` from the holomorphy of the secant function `a ↦ [-a, 0] Ev B_0(·, a)` (A5)

`C^up_sub(x) = -2√(2π/(3x)) Re G(a(x))`, `G(a) = (B_{0,ev}(0;a) - B_{0,ev}(-a;a))/a` (`G(0) = ∂_q B_{0,ev}(0;0)`) for real `a`.  If `G` extends to a
holomorphic function on a disc (`hGd`, `hGeq`), then `C^up_sub` is `C²` near `ξ_*` with bounded derivatives (`ecsubReg_of_holo`): `a(x)` is `C²`
(`aOfX_c2`), `Re G` is `C²` on the real points of the disc (`real_chain_bounds`), `x ↦ √(2π/(3x))` is smooth, and the bounds follow by compactness.
The hypothesis `hGd` is the joint `C²`/analyticity of `ampB_0` through the Cauchy form `G(a) = ∫_0^1 Ev(ampB_0(·,a))(ζ_t)/(ζ_t + a) dt`
(`divQ_ampB0_eq`); `ampB0_smooth` gives only joint `C¹`, which is the open input.  Class: proved under that explicit hypothesis.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

/-- **`ECsubRegFn f`**: `C²` regularity of a secant coefficient `f : ℝ → ℝ` on `[ξ_* - r₀, ξ_* + r₀]`
with bounded derivatives (`cts:regI-vdC`, `ctu:Csub`). -/
def ECsubRegFn (f : ℝ → ℝ) : Prop := ∃ r0 C : ℝ, 0 < r0 ∧ 0 < C ∧
  ContDiffOn ℝ 2 f (Icc (xiStar - r0) (xiStar + r0)) ∧
  ∀ x ∈ Icc (xiStar - r0) (xiStar + r0),
    |f x| ≤ C ∧ |derivWithin f (Icc (xiStar - r0) (xiStar + r0)) x| ≤ C ∧
      |iteratedDerivWithin 2 f (Icc (xiStar - r0) (xiStar + r0)) x| ≤ C

/-- **`ECsubRegFn f` from the holomorphy of the secant function** (`cts:regI-vdC`, `ctu:Csub`).
Class: proved under `hGd`, `hGeq`, `hf`. -/
theorem ecsubRegFn_of_holo {f : ℝ → ℝ} {B : ℂ → ℂ → ℂ} {G : ℂ → ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hGd : DifferentiableOn ℂ G (ball 0 ρ))
    (hGeq : ∀ a : ℝ, |a| < ρ → G (a : ℂ) =
      if a = 0 then deriv (fun q : ℂ => B q 0) 0 else (B 0 (a : ℂ) - B (-(a : ℂ)) (a : ℂ)) / (a : ℂ))
    (hf : ∀ x : ℝ, f x =
      if aOfX x = 0 then -2 * Real.sqrt (2 * π / (3 * x)) * (deriv (fun q : ℂ => B q 0) 0).re
      else -2 * Real.sqrt (2 * π / (3 * x)) *
        ((B 0 (aOfX x : ℂ) - B (-(aOfX x : ℂ)) (aOfX x : ℂ)) / (aOfX x : ℂ)).re) :
    ECsubRegFn f := by
  obtain ⟨r, κ, B', hr, hκ, hB', H⟩ := aOfX_c2
  have hξ := xiStar_pos
  set ρ' : ℝ := ρ / 2 with hρ'
  have hρ'pos : 0 < ρ' := half_pos hρ
  have hGc : ContinuousOn G (closedBall (0 : ℂ) ρ') :=
    hGd.continuousOn.mono (closedBall_subset_ball (half_lt_self hρ))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) ρ').exists_bound_of_continuousOn hGc
  have hGb : ∀ z ∈ ball (0 : ℂ) ρ', ‖G z‖ ≤ max M 0 := fun z hz =>
    (hM z (ball_subset_closedBall hz)).trans (le_max_left _ _)
  have hGd' : DifferentiableOn ℂ G (ball 0 ρ') := hGd.mono (ball_subset_ball (half_le_self hρ.le))
  set rw : ℝ := min (min r (xiStar / 2)) (κ * (ρ' / 8)) with hrw
  have hrwpos : 0 < rw := lt_min (lt_min hr (by positivity)) (by positivity)
  -- `C²` at every point of the window
  have hcd : ∀ x : ℝ, |x - xiStar| < rw → ContDiffAt ℝ 2 f x := by
    intro x hx
    have hxr : |x - xiStar| < r := hx.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hxξ : |x - xiStar| < xiStar / 2 := hx.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hxκ : |x - xiStar| < κ * (ρ' / 8) := hx.trans_le (min_le_right _ _)
    have hx0 : 0 < x := by have := (abs_lt.mp hxξ).1; linarith
    obtain ⟨hcx, hk, -, -⟩ := H x hxr
    have hau : |aOfX x| < ρ' / 4 := by
      by_contra hcon
      push Not at hcon
      nlinarith only [hk, hxκ, hcon, hκ, mul_le_mul_of_nonneg_left hcon hκ.le, mul_pos hκ hρ'pos]
    obtain ⟨hcH, -, -⟩ := real_chain_bounds hρ'pos hGd' hGb hcx hau
    have hcc : ContDiffAt ℝ 2 (fun y : ℝ => -2 * Real.sqrt (2 * π / (3 * y))) x := by
      have h1 : ContDiffAt ℝ 2 (fun y : ℝ => 2 * π / (3 * y)) x :=
        contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id) (by positivity)
      exact contDiffAt_const.mul (h1.sqrt (by positivity))
    have hprod := hcc.mul hcH
    refine hprod.congr_of_eventuallyEq ?_
    have hmem : ball xiStar rw ∈ 𝓝 x := isOpen_ball.mem_nhds (by simpa [Real.dist_eq] using hx)
    filter_upwards [hmem] with y hy
    have hy' : |y - xiStar| < rw := by simpa [Real.dist_eq] using hy
    have hyr : |y - xiStar| < r := hy'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hyκ : |y - xiStar| < κ * (ρ' / 8) := hy'.trans_le (min_le_right _ _)
    obtain ⟨-, hky, -, -⟩ := H y hyr
    have hay : |aOfX y| < ρ := by
      by_contra hcon
      push Not at hcon
      nlinarith only [hky, hyκ, hcon, hκ, hρ'pos, hρ', mul_le_mul_of_nonneg_left hcon hκ.le, mul_pos hκ hρ'pos]
    have := hGeq (aOfX y) hay
    show f y = (-2 * Real.sqrt (2 * π / (3 * y))) * (G (aOfX y : ℂ)).re
    rw [this, hf y]
    split_ifs <;> rfl
  -- bounds by compactness on `[ξ_* - rw/2, ξ_* + rw/2]`
  have hopen : IsOpen (ball xiStar rw) := isOpen_ball
  have hcdOn : ContDiffOn ℝ 2 f (ball xiStar rw) := fun x hx =>
    (hcd x (by simpa [Real.dist_eq] using hx)).contDiffWithinAt
  have hd1 : ContDiffOn ℝ 1 (deriv f) (ball xiStar rw) := hcdOn.deriv_of_isOpen hopen (by norm_num)
  have hc0 : ContinuousOn f (ball xiStar rw) := hcdOn.continuousOn
  have hc1 : ContinuousOn (deriv f) (ball xiStar rw) := hd1.continuousOn
  have hc2 : ContinuousOn (deriv (deriv f)) (ball xiStar rw) := hd1.continuousOn_deriv_of_isOpen hopen le_rfl
  have hsub : closedBall xiStar (rw / 2) ⊆ ball xiStar rw := closedBall_subset_ball (half_lt_self hrwpos)
  have hK : IsCompact (closedBall xiStar (rw / 2)) := isCompact_closedBall _ _
  obtain ⟨B0, hB0⟩ := hK.exists_bound_of_continuousOn (hc0.mono hsub)
  obtain ⟨B1, hB1⟩ := hK.exists_bound_of_continuousOn (hc1.mono hsub)
  obtain ⟨B2, hB2⟩ := hK.exists_bound_of_continuousOn (hc2.mono hsub)
  set Cb : ℝ := max (max B0 B1) B2 + 1 with hCb
  have hCbpos : 0 < Cb := by
    have : 0 ≤ max (max B0 B1) B2 := by
      have h0 := (norm_nonneg _).trans (hB0 xiStar (by simp; positivity))
      exact h0.trans ((le_max_left _ _).trans (le_max_left _ _))
    linarith
  refine ⟨rw / 2, Cb, half_pos hrwpos, hCbpos, ?_, fun x hx => ?_⟩
  · intro x hx
    exact (hcd x (by
      have := hx.1; have := hx.2
      rw [abs_lt]; constructor <;> linarith)).contDiffWithinAt
  · have hxb : x ∈ closedBall xiStar (rw / 2) := by
      rw [mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [hx.1, hx.2]
    have hxw : |x - xiStar| < rw := by
      have := hx.1; have := hx.2
      rw [abs_lt]; constructor <;> linarith
    have h0 : |f x| ≤ Cb := by
      have := hB0 x hxb; rw [Real.norm_eq_abs] at this
      have : B0 ≤ max (max B0 B1) B2 := (le_max_left _ _).trans (le_max_left _ _)
      linarith [hB0 x hxb, Real.norm_eq_abs (f x)]
    have h1 : |deriv f x| ≤ Cb := by
      have := hB1 x hxb; rw [Real.norm_eq_abs] at this
      have : B1 ≤ max (max B0 B1) B2 := (le_max_right _ _).trans (le_max_left _ _)
      linarith [hB1 x hxb, Real.norm_eq_abs (deriv f x)]
    have h2 : |deriv (deriv f) x| ≤ Cb := by
      have := hB2 x hxb; rw [Real.norm_eq_abs] at this
      have : B2 ≤ max (max B0 B1) B2 := le_max_right _ _
      linarith [hB2 x hxb, Real.norm_eq_abs (deriv (deriv f) x)]
    have hw := within_bounds (f := f) (I := Icc (xiStar - rw / 2) (xiStar + rw / 2)) rfl hx (hcd x hxw) hCbpos.le h1 h2
    exact ⟨h0, hw.1, hw.2⟩

/-- **`ECsubReg` from the holomorphy of the secant function.**  Class: proved under `hGd`, `hGeq`. -/
theorem ecsubReg_of_holo {G : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hGd : DifferentiableOn ℂ G (ball 0 ρ))
    (hGeq : ∀ a : ℝ, |a| < ρ → G (a : ℂ) =
      if a = 0 then deriv (fun q : ℂ => B0ev q 0) 0 else (B0ev 0 (a : ℂ) - B0ev (-(a : ℂ)) (a : ℂ)) / (a : ℂ)) :
    ECsubReg :=
  ecsubRegFn_of_holo hρ hGd hGeq (fun _ => rfl)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.ecsubRegFn_of_holo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ecsubRegFn_of_holo

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.ecsubReg_of_holo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ecsubReg_of_holo

end FormalResearch.ModularBootstrap.FiveTerm
