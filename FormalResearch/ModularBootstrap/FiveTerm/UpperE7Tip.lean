module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Skeleton
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Shell
public import FormalResearch.ModularBootstrap.Upper.Ramped.CombToAiryCont
public import FormalResearch.Special.LangerHadamard

/-!
# FIVE-U package E7, part 13: continuity of the tip exponent through `x = ξ_*`

`x ↦ ∂_y 𝒦(x, ξ_*)` is continuous on `(3ξ_*/4, ∞)` (`continuousOn_derivK_xiStar`), hence `tipE7 c` is continuous there
(`continuousOn_tipE7`).  The proof uses the general formula `deriv_langerK_eq`
`∂_y𝒦 = -L'(x-y) - D_y(x,y)/D(x,y) + H'(x+y)` and, for `x` near `ξ_*`, the Hadamard formula
`D_y(x, ξ_*) = ∫₀¹ t τ''(x + t(ξ_* - x)) dt` (`deriv_langerD_eq`), rewritten by `t ↦ 1 - t` as `hadInt (1-t) τ'' ξ_* x`,
continuous in `x` by `continuousOn_hadInt`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap FormalResearch.Special

lemma hadInt_swap (w K : ℝ → ℝ) (a b : ℝ) :
    hadInt w K a b = hadInt (fun t => w (1 - t)) K b a := by
  unfold hadInt
  set f : ℝ → ℝ := fun t => w t * K (a + t * (b - a)) with hf
  have h := intervalIntegral.integral_comp_sub_left f (d := (1 : ℝ)) (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [hf]
  congr 2; ring

lemma continuousOn_derivD_xiStar :
    ContinuousOn (fun x : ℝ => deriv (langerD x) xiStar) (ball xiStar (xiStar / 4)) := by
  have hξ := xiStar_pos
  have hsub : ball xiStar (xiStar / 4) ⊆ Ioi 0 := by
    intro y hy
    rw [mem_ball, Real.dist_eq, abs_lt] at hy
    show 0 < y
    linarith [hy.1]
  have hK : ContinuousOn (deriv (deriv langerTau)) (ball xiStar (xiStar / 4)) :=
    contDiffOn_deriv2_langerTau.continuousOn.mono hsub
  have hc := continuousOn_hadInt (w := fun t => 1 - t) (c := xiStar) (ρ := xiStar / 4)
    (by fun_prop) hK
  refine hc.congr fun x hx => ?_
  have hx' : x ∈ ball xiStar (xiStar / 4) := hx
  rw [mem_ball, Real.dist_eq, abs_lt] at hx'
  have hxb : xiStar ∈ ball x (xiStar / 4) := by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx'.1, hx'.2]
  rw [deriv_langerD_eq (by linarith [hx'.1]) hxb, hadInt_swap]
  congr 1
  funext t
  ring

lemma continuousAt_langerD_xiStar {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun z : ℝ => langerD z xiStar) x := by
  have : (fun z : ℝ => langerD z xiStar) = langerD xiStar := funext fun z => langerD_comm z xiStar
  rw [this]
  exact (contDiffAt_langerD 0 xiStar_pos hx).continuousAt

lemma continuousAt_derivK_near {x : ℝ} (hx : x ∈ ball xiStar (xiStar / 4)) :
    ContinuousAt (fun z : ℝ => deriv (fun y => langerK z y) xiStar) x := by
  have hξ := xiStar_pos
  have hmem := hx
  rw [mem_ball, Real.dist_eq, abs_lt] at hmem
  have hx0 : 0 < x := by linarith [hmem.1]
  have hform : (fun z : ℝ => deriv (fun y => langerK z y) xiStar) =ᶠ[𝓝 x]
      fun z => -deriv langerL (z - xiStar) - deriv (langerD z) xiStar / langerD z xiStar +
        combHDeriv (z + xiStar) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    have hz' := hz
    rw [mem_ball, Real.dist_eq, abs_lt] at hz'
    exact deriv_langerK_eq (by linarith [hz'.1]) hξ
  refine ContinuousAt.congr ?_ hform.symm
  have h1 : ContinuousAt (fun z : ℝ => deriv langerL (z - xiStar)) x :=
    (((contDiff_langerL 1).continuous_deriv le_rfl).comp (continuous_id.sub continuous_const)).continuousAt
  have h3 : ContinuousAt (fun z : ℝ => combHDeriv (z + xiStar)) x := by
    have := (hasDerivAt_combHDeriv (by linarith : 0 < x + xiStar)).continuousAt
    exact this.comp (f := fun z : ℝ => z + xiStar) (by fun_prop)
  have h2 : ContinuousAt (fun z : ℝ => deriv (langerD z) xiStar) x :=
    continuousOn_derivD_xiStar.continuousAt (isOpen_ball.mem_nhds hx)
  exact ((h1.neg).sub (h2.div (continuousAt_langerD_xiStar hx0) (langerD_pos hx0 hξ).ne')).add h3

lemma continuousAt_derivK_far {x : ℝ} (hx : xiStar < x) :
    ContinuousAt (fun z : ℝ => deriv (fun y => langerK z y) xiStar) x := by
  have hξ := xiStar_pos
  have hx0 : 0 < x := by linarith
  have hform : (fun z : ℝ => deriv (fun y => langerK z y) xiStar) =ᶠ[𝓝 x]
      fun z => 1 / langerTau z + (-π / Real.sinh (π * (z - xiStar)) + π / Real.sinh (π * (z + xiStar))) := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact FiveTerm.UpperDesign.deriv_langerK_xiStar hz
  refine ContinuousAt.congr ?_ hform.symm
  have hτ : ContinuousAt langerTau x := (contDiffOn_langerTau 0).continuousOn.continuousAt (Ioi_mem_nhds hx0)
  have hτ0 : langerTau x ≠ 0 := by
    have := langerTau_strictMonoOn (Set.mem_Ioi.2 hξ) (Set.mem_Ioi.2 hx0) hx
    rw [langerTau_xiStar] at this
    exact this.ne'
  have s1 : Real.sinh (π * (x - xiStar)) ≠ 0 :=
    (Real.sinh_pos_iff.2 (by nlinarith [Real.pi_pos])).ne'
  have s2 : Real.sinh (π * (x + xiStar)) ≠ 0 :=
    (Real.sinh_pos_iff.2 (by nlinarith [Real.pi_pos])).ne'
  have c1 : ContinuousAt (fun z : ℝ => Real.sinh (π * (z - xiStar))) x := by fun_prop
  have c2 : ContinuousAt (fun z : ℝ => Real.sinh (π * (z + xiStar))) x := by fun_prop
  exact (continuousAt_const.div hτ hτ0).add
    ((continuousAt_const.div c1 s1).add (continuousAt_const.div c2 s2))

lemma continuousOn_derivK_xiStar :
    ContinuousOn (fun x : ℝ => deriv (fun y => langerK x y) xiStar) (Ioi (3 * xiStar / 4)) := by
  have hξ := xiStar_pos
  refine continuousOn_of_forall_continuousAt fun x hx => ?_
  have hx' : 3 * xiStar / 4 < x := hx
  by_cases h : xiStar < x
  · exact continuousAt_derivK_far h
  · exact continuousAt_derivK_near (by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)

lemma continuousOn_tipE7 (c : ℝ) : ContinuousOn (tipE7 c) (Ioi (3 * xiStar / 4)) := by
  unfold tipE7
  exact (continuousOn_const.mul continuousOn_derivK_xiStar).neg

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.continuousOn_tipE7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuousOn_tipE7

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
