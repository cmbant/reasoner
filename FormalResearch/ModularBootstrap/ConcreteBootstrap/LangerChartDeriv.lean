module

public import FormalResearch.ModularBootstrap.ConcreteBootstrap.LangerChart

/-!
# Continuity of `Δ'` for the Virasoro chart

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.ConcreteBootstrap

open FormalResearch.Special
open PoissonJensen

/-- `Δ'` is continuous on a window inside the chart disc. -/
lemma continuousOn_deriv_virasoroDeltaChart {c' a b : ℝ} (hc' : 0 < c')
    (ha_bd : -(virasoroAC c' ^ 2) ≤ a) (hb_bd : b ≤ virasoroAC c' ^ 2) (hab : a ≤ b) :
    ContinuousOn (deriv (virasoroDeltaChart c')) (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  have hu_mem : ∀ u ∈ Icc a b, |u| ≤ virasoroAC c' ^ 2 := fun u hu =>
    abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  intro u hu
  let x : ℝ := u * c' ^ (-(2 / 3 : ℝ))
  have hx_open : |x| < virasoroRUInf := by
    have h1 := virasoro_u_mem_open_ball hc' (u := (u : ℂ))
      (by simpa [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs] using hu_mem u hu)
    have hux : ((u : ℂ) * ((c' ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)) = ((x : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
    rwa [hux, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at h1
  have hderiv_eq : EqOn (deriv (virasoroDeltaChart c'))
      (fun t : ℝ => c' ^ (1 / 3 : ℝ) * (deriv virasoroXiInf ((t * c' ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)).re)
      (Icc a b) := fun t ht =>
    (virasoroDeltaChart_hasDerivAt hc' (hu_mem t ht)).deriv
  have hcont_rhs : ContinuousOn
      (fun t : ℝ => c' ^ (1 / 3 : ℝ) * (deriv virasoroXiInf ((t * c' ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)).re)
      (Icc a b) := fun t ht => by
    have htu : (((t * c' ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)) ∈ ball (0 : ℂ) virasoroRUInf := by
      have h1 := virasoro_u_mem_open_ball hc' (u := (t : ℂ))
        (by simpa [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs] using hu_mem t ht)
      rwa [← Complex.ofReal_mul] at h1
    have hc_at : ContinuousAt (deriv virasoroXiInf) (((t * c' ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)) :=
      (virasoroXiInf_an.deriv _ htu).continuousAt
    have hlin : Continuous (fun s : ℝ => (((s * c' ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ))) :=
      Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)
    have hcomp : ContinuousAt
        (fun s : ℝ => (deriv virasoroXiInf ((s * c' ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)).re) t :=
      Complex.continuous_re.continuousAt.comp
        (hc_at.comp (f := fun s : ℝ => (((s * c' ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ))) hlin.continuousAt)
    exact (continuousAt_const.mul hcomp).continuousWithinAt
  exact (hcont_rhs.congr hderiv_eq) u hu

end FormalResearch.ModularBootstrap.ConcreteBootstrap
