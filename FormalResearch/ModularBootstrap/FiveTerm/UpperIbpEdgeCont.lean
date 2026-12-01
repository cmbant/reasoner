module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpAmpBound

/-!
# Continuity of the edge amplitude `v ↦ upperAmp δ F k (v + i/2)` on all of `ℝ`

C11 (2), `cts:regI-vdC`.  **Proved.**  On the edge `Im b = 1/2` the regulariser `1 - (1-δ) ζ_D(b)` lies in the slit plane for every
real `Re b` (`one_sub_one_sub_delta_zetaD_mem_slitPlane`), so `upperAmpOut` (= `upperAmp` on the edge) is complex differentiable at
every edge point, not only on the outer half strips.  This gives the continuity hypothesis `ContinuousOn B (V '' [-s₁,s₁])` of the
tail identity.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip
open FormalResearch.ModularBootstrap.Upper.Hankel

noncomputable section

/-- `upperAmpOut δ F k` is complex differentiable at every edge point `v + i/2`. -/
lemma differentiableAt_upperAmpOut_edge {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (bandUpper (1 / 8))) {k : ℝ} (hk : 0 < k) (v : ℝ) :
    DifferentiableAt ℂ (upperAmpOut δ F k) ((v : ℂ) + Complex.I / 2) := by
  have hδ4 : δ < 1 / 4 := by linarith
  set b : ℂ := (v : ℂ) + Complex.I / 2 with hb
  have hbim : b.im = 1 / 2 := by simp [hb]
  have hbim0 : 0 < b.im := by rw [hbim]; norm_num
  have hbη : b.im < 1 / 2 + etaDelta δ := by
    have := (etaDelta_mem hδ0 hδ4).1
    rw [hbim]; linarith
  have hb8 : b ∈ bandUpper (1 / 8) := by
    change |b.im - 1 / 2| < 1 / 8
    rw [hbim]; norm_num
  have hopen8 : IsOpen (bandUpper (1 / 8)) :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
  have hstrip : b ∈ imStrip := ⟨hbim0, by rw [hbim]; norm_num⟩
  have hζ : DifferentiableAt ℂ zetaD b :=
    differentiableOn_zetaD_imStrip.differentiableAt (isOpen_imStrip.mem_nhds hstrip)
  have hslit : (1 - ((1 - δ : ℝ) : ℂ) * zetaD b) ∈ Complex.slitPlane :=
    one_sub_one_sub_delta_zetaD_mem_slitPlane hδ0 hδ4 hbim0 hbη
  have hreg_d : DifferentiableAt ℂ (fun w : ℂ => (1 - ((1 - δ : ℝ) : ℂ) * zetaD w) ^ (-(1 / 2 : ℂ))) b :=
    (((differentiableAt_const _).sub ((differentiableAt_const _).mul hζ)).cpow (differentiableAt_const _) hslit)
  have h1 : DifferentiableAt ℂ ampFix b :=
    differentiableOn_ampFix.differentiableAt (hopen8.mem_nhds hb8)
  have h2 : DifferentiableAt ℂ F b := hF.differentiableAt (hopen8.mem_nhds hb8)
  have h3 : DifferentiableAt ℂ (fun w : ℂ => w ^ (1 / 2 : ℂ)) b :=
    differentiableAt_id.cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inr hbim0.ne'))
  have h4 : DifferentiableAt ℂ (fun w : ℂ => hankelEps ((k : ℂ) * w)) b := by
    refine (differentiableOn_hankelEps.differentiableAt ?_).comp b (by fun_prop)
    refine (isOpen_lt continuous_const Complex.continuous_im).mem_nhds ?_
    show 0 < ((k : ℂ) * b).im
    rw [Complex.im_ofReal_mul]; exact mul_pos hk hbim0
  unfold upperAmpOut smoothAmp
  exact hreg_d.mul (((h1.mul h2.cexp).mul h3).mul ((differentiableAt_const _).add h4))

/-- **The reflected edge amplitude `B(v) = conj A(v + i/2)` is continuous on `ℝ`.**  Class: proved. -/
theorem continuous_upperAmp_edge {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (bandUpper (1 / 8))) {k : ℝ} (hk : 0 < k) :
    Continuous fun v : ℝ => starRingEnd ℂ (upperAmp δ F k ((v : ℂ) + Complex.I / 2)) := by
  have hfun : (fun v : ℝ => starRingEnd ℂ (upperAmp δ F k ((v : ℂ) + Complex.I / 2))) =
      fun v : ℝ => starRingEnd ℂ (upperAmpOut δ F k ((v : ℂ) + Complex.I / 2)) :=
    funext fun v => by rw [upperAmp_eq_upperAmpOut hδ0 hδ1 F k v]
  rw [hfun]
  refine Complex.continuous_conj.comp (continuous_iff_continuousAt.mpr fun v => ?_)
  exact (differentiableAt_upperAmpOut_edge hδ0 hδ1 hF hk v).continuousAt.comp
    (f := fun v : ℝ => (v : ℂ) + Complex.I / 2) (by fun_prop)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.continuous_upperAmp_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuous_upperAmp_edge

end

end FormalResearch.ModularBootstrap.FiveTerm
