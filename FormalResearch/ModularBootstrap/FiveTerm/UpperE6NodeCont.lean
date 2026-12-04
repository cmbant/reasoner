module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6NodeAux
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5HiClose
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6ExpAux
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBandTarget
public import FormalResearch.ModularBootstrap.FiveTerm.VirasoroDatum
public import FormalResearch.ModularBootstrap.FiveTerm.UpperSmoothEnv

/-!
# FIVE-U package E6, S8: continuity of the right-hand side of the floor (node closure)

`yOfX_continuous`, `combAmp_continuousOn`, `epsTip_continuousOn` (on `x > ξ_*`) and `coshm1II_continuousOn` (on
`x ≥ ξ_* + ρ`, from `coshm1II_lip`).  Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open UpperDesign OuterStrip

theorem yOfX_continuous : Continuous yOfX := by
  unfold yOfX
  refine Real.continuous_sqrt.comp (Continuous.div (by fun_prop) (by fun_prop) fun x => ?_)
  have := Real.cosh_pos (π * x)
  have h2 : (0 : ℝ) < √2 := by positivity
  linarith

theorem combAmpOf_continuousOn (D : OuterStrip.UpperDatum) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ContinuousOn (combAmpOf D.toOuterStripDatum δ) (Ioi xiStar) := by
  have hy : ∀ x ∈ Ioi xiStar, yOfX x ∈ Ioo (0 : ℝ) 1 := fun x hx => yOfX_mem hx
  have hmem : ∀ x ∈ Ioi xiStar, Complex.I * (yOfX x : ℂ) ∈ closure halfDisc \ {1} := by
    intro x hx
    obtain ⟨h0, h1⟩ := hy x hx
    refine ⟨mem_closure_halfDisc (by simp [abs_of_pos h0, h1.le]) (by simp), ?_⟩
    intro h
    have := congrArg Complex.re h
    simp at this
  have hm : ContinuousOn (fun x : ℝ => ‖mEps δ (Complex.I * (yOfX x : ℂ))‖) (Ioi xiStar) :=
    ((continuousOn_mEps hδ0 hδ1).comp
      (continuous_const.mul (Complex.continuous_ofReal.comp yOfX_continuous)).continuousOn hmem).norm
  have hW : ContinuousOn (fun x : ℝ => D.Wslit (yOfX x)) (Ioi xiStar) :=
    D.hWslit_cont.comp yOfX_continuous.continuousOn hy
  have hf_eq : Set.EqOn (fun x : ℝ => ‖fDelta D.Gout δ (Complex.I * (yOfX x : ℂ))‖)
      (fun x : ℝ => ‖mEps δ (Complex.I * (yOfX x : ℂ))‖ * ((1 - yOfX x ^ 2) / D.Wslit (yOfX x))) (Ioi xiStar) := by
    intro x hx
    dsimp only
    obtain ⟨hy0, hy1⟩ := hy x hx
    have h1y : 0 < 1 - yOfX x ^ 2 := by nlinarith only [hy0, hy1]
    have hWpos : 0 < D.Wslit (yOfX x) := D.hWslit_pos (yOfX x) ⟨hy0, hy1⟩
    have hGn : ‖D.Gout (Complex.I * (yOfX x : ℂ))‖ = D.Wslit (yOfX x) := by
      rw [D.gout_polar (yOfX x) ⟨hy0, hy1⟩, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hWpos,
        Complex.norm_exp]
      simp
    unfold fDelta fStar
    rw [norm_mul, norm_div, hGn]
    congr 2
    rw [show (1 : ℂ) + (Complex.I * (yOfX x : ℂ)) ^ 2 = ((1 - yOfX x ^ 2 : ℝ) : ℂ) by
        push_cast; rw [mul_pow, Complex.I_sq]; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1y]
  have hf : ContinuousOn (fun x : ℝ => ‖fDelta D.Gout δ (Complex.I * (yOfX x : ℂ))‖) (Ioi xiStar) := by
    refine ContinuousOn.congr (f := fun x : ℝ => ‖mEps δ (Complex.I * (yOfX x : ℂ))‖ *
        ((1 - yOfX x ^ 2) / D.Wslit (yOfX x))) ?_ hf_eq
    refine hm.mul ?_
    refine (continuousOn_const.sub (yOfX_continuous.pow 2).continuousOn).div hW fun x hx => ?_
    exact (D.hWslit_pos (yOfX x) (hy x hx)).ne'
  have hT : ContinuousOn (fun x : ℝ => (TXi x) ^ (-(3 / 2) : ℝ)) (Ioi xiStar) := by
    refine ContinuousOn.congr (f := fun x : ℝ => (yOfX x ^ 2) ^ (-(3 / 2) : ℝ)) ?_ fun x hx => by
      simp only [TXi_eq hx]
    refine ContinuousOn.rpow_const ((yOfX_continuous.pow 2).continuousOn) fun x hx => Or.inl ?_
    have := (hy x hx).1
    positivity
  exact (continuousOn_const.mul hf).mul hT

theorem combAmp_continuousOn {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ContinuousOn (combAmp δ) (Ioi xiStar) :=
  combAmpOf_continuousOn virasoroUpperDatum hδ0 hδ1

theorem epsTip_continuousOn (c : ℝ) : ContinuousOn (epsTip c) (Ioi xiStar) := by
  unfold epsTip
  refine continuousOn_const.mul ?_
  refine ContinuousOn.sub ?_ (yOfX_continuous.pow 2).continuousOn
  refine ContinuousOn.zpow₀ yOfX_continuous.continuousOn _ fun x hx => Or.inl ?_
  exact (yOfX_mem hx).1.ne'

theorem coshm1II_continuousOn (P : UpperParams) {c ρ0 : ℝ} (hc : 1 < c) (hρ : 0 < ρ0)
    (hδ0 : 0 < delta P.toCutoffParams c) (hδ1 : delta P.toCutoffParams c ≤ 1 / 4)
    (hCb : P.Cbuf * (c ^ (-1 : ℝ) * Real.log c) ≤ 1 / 4) (hA : Acoef c ≤ 1) :
    ContinuousOn (coshm1II P c) (Ici (xiStar + ρ0)) := by
  have hl : LipschitzOnWith (Real.toNNReal (18 / ρ0)) (coshm1II P c) (Ici (xiStar + ρ0)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    exact UpperE8.coshm1II_lip P hc hρ hδ0 hδ1 hCb hA hx hy
  exact hl.continuousOn

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.combAmp_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms combAmp_continuousOn

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.epsTip_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms epsTip_continuousOn

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.coshm1II_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coshm1II_continuousOn

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
