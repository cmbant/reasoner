module

public import FormalResearch.ModularBootstrap.Mixtures.JetsPoissonForm

/-!
# Jets of the Poisson form `L_f(P(z))` at the tip (`ctu:jets` (a))

`constant_term_universality.tex`, Lemma ctu.2 (`ctu:jets`) (a): with `f = log(A(x(t))/A(ξ_*))`, `ℓ(0) = f''(0)`,

`L_f(P(z)) = (8 I₁(A)/π) z - 8 ℓ(0) z² + (-24 I₁(A)/π - 128 I₃(A)/(3π)) z³ + o(z³)`  (`z → 0⁺` along the real axis).

* `lfPoisson_jet`: this three-term jet for `x ↦ Re L_f(P(x))` along `𝓝[>] 0` (`Jet`), with the explicit `z²` coefficient
  `-8 ℓ(0)` (`ellAmp A 0 = ℓ(0)`).  The `z` and `z³` coefficients are the odd jets used for `g₁, g₃` (`g1OutWA_eq`, `g3OutWA_eq`).

`G_{A,4}` is holomorphic across `z = 0` (`GA4_local_zero`), so the real-axis jet is the Taylor jet.  Proved unconditionally.
-/

@[expose] public section

open Complex Filter Topology Metric Set MeasureTheory Asymptotics
open scoped Real
open FormalResearch.SignUncertainty.CtOuter
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.FiveTerm.StripOuter

namespace FormalResearch.ModularBootstrap.Mixtures

/-- **`ctu:jets` (a), jet of `L_f(P(z))` at the tip along the real axis**: for `f = logAmp A`,
`Re L_f(P(x)) = (8 I₁/π) x - 8 ℓ(0) x² + (-24 I₁/π - 128 I₃/(3π)) x³ + o(x³)` as `x → 0⁺`. -/
theorem lfPoisson_jet {A : ℝ → ℝ} (hA : JetAmplitude A) :
    Jet (𝓝[>] (0 : ℝ)) (fun x : ℝ => (lfPoisson (logAmp A) (pCoord (x : ℂ))).re) 0
      (8 * I1Amp A / π) (-(8 * ellAmp A 0)) (-(24 * I1Amp A / π) - 128 * I3Amp A / (3 * π)) := by
  have hpi := Real.pi_pos
  have hamp := amp_aRel hA
  obtain ⟨lo, hlo, hAlo⟩ := hA.lower
  obtain ⟨b, hb, hab⟩ := amp_quot hamp
  have hJ := jet_re_hbarA hamp hb hab
  rw [d1_aRel_eq hA hb hab, h1_aRel_eq hA, quot_zero_aRel hA hb hab, aRel_zero A hlo hAlo] at hJ
  have hc := Jet.comp nhdsGT_le_nhds0 hJ jet_epsR tendsto_epsR
  refine (hc.of_eq rfl ?_ ?_ ?_).congr_ev ?_
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    have hxc : (x : ℂ) ∈ halfDisc :=
      ⟨by simpa [abs_of_pos hx.1] using hx.2, by simpa using hx.1⟩
    rw [← hbarA_aRel_eq_lfPoisson hA hxc, sInv_real]

end FormalResearch.ModularBootstrap.Mixtures

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.lfPoisson_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.lfPoisson_jet
