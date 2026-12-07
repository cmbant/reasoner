module

public import FormalResearch.ModularBootstrap.Mixtures.JetsPoissonJets
public import FormalResearch.ModularBootstrap.FiveTerm.VirasoroG3Taylor
public import Mathlib.Analysis.Complex.TaylorSeries

/-!
# The complex Taylor expansion of `L_f(P(z))` at the tip (`ctu:jets` (a))

`constant_term_universality.tex`, Lemma ctu.2 (`ctu:jets`) (a): the expansion
`L_f(P(z)) = (8 I₁/π) z - 8 ℓ(0) z² + (-24 I₁/π - 128 I₃/(3π)) z³ + O(z⁴)` as a complex `z → 0`.

* `isBigO_taylor_four`: a function holomorphic on a disc with Taylor coefficients `c₀,…,c₃` equals the cubic polynomial
  up to `O(z⁴)`.
* `exists_lfPoisson_extension`: for every `JetAmplitude A` there are `ρ ∈ (0, 1/4]` and `L` holomorphic on `|z| < ρ` with
  `L = L_f ∘ P` on `Ω ∩ {|z| < ρ}`, `G_{A,4} = exp L` on `closure Ω ∩ {|z| < ρ}`, `L(0) = 0`, and the Taylor
  coefficients of the displayed expansion, including the complex `O(z⁴)` remainder.

Proved.
-/

@[expose] public section

open Complex Filter Topology Metric Set MeasureTheory Asymptotics
open scoped Real
open FormalResearch.SignUncertainty.CtOuter
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.FiveTerm.StripOuter

namespace FormalResearch.ModularBootstrap.Mixtures

/-- A function holomorphic on a disc about `0` is its cubic Taylor polynomial up to `O(z⁴)`. -/
lemma isBigO_taylor_four {G : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hG : DifferentiableOn ℂ G (ball (0 : ℂ) ρ))
    {c0 c1 c2 c3 : ℂ} (h0 : G 0 = c0) (h1 : deriv G 0 = c1) (h2 : deriv (deriv G) 0 / 2 = c2)
    (h3 : deriv (deriv (deriv G)) 0 / 6 = c3) :
    (fun z : ℂ => G z - (c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3)) =O[𝓝 0] fun z => z ^ 4 := by
  have hA : AnalyticAt ℂ G 0 := hG.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
  have hS := hA.hasFPowerSeriesAt.isBigO_sub_partialSum_pow 4
  have hnorm : (fun z : ℂ => ‖z‖ ^ 4) =O[𝓝 0] fun z : ℂ => z ^ 4 :=
    (isBigO_of_le _ fun z => by simp [norm_pow])
  refine (hS.trans hnorm).congr_left (fun z => ?_)
  simp only [zero_add, FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, FormalMultilinearSeries.ofScalars_apply_eq, iteratedDeriv_zero,
    iteratedDeriv_succ, smul_eq_mul]
  rw [← h0, ← h1, ← h2, ← h3]
  norm_num [Nat.factorial]

/-- **`ctu:jets` (a), holomorphic extension of `L_f ∘ P` across the tip with its Taylor expansion**: for every
`JetAmplitude A` there are `ρ ∈ (0, 1/4]` and `L` holomorphic on `|z| < ρ` with `L = L_f ∘ P` on `Ω ∩ {|z| < ρ}`,
`G_{A,4} = exp L` on `closure Ω ∖ {±i}` there, `L(0) = 0` and
`L(z) = (8 I₁/π) z - 8 ℓ(0) z² + (-24 I₁/π - 128 I₃/(3π)) z³ + O(z⁴)` for complex `z → 0`. -/
theorem exists_lfPoisson_extension {A : ℝ → ℝ} (hA : JetAmplitude A) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 4 ∧ ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball (0 : ℂ) ρ) ∧
      (∀ z ∈ halfDisc, ‖z‖ < ρ → L z = lfPoisson (logAmp A) (pCoord z)) ∧
      (∀ z ∈ closure halfDisc \ {Complex.I, -Complex.I}, ‖z‖ < ρ → GA4 A z = Complex.exp (L z)) ∧
      L 0 = 0 ∧
      (fun z : ℂ => L z - (((8 * I1Amp A / π : ℝ) : ℂ) * z + ((-(8 * ellAmp A 0) : ℝ) : ℂ) * z ^ 2 +
        ((-(24 * I1Amp A / π) - 128 * I3Amp A / (3 * π) : ℝ) : ℂ) * z ^ 3)) =O[𝓝 0] fun z => z ^ 4 := by
  have hamp := amp_aRel hA
  obtain ⟨δ, hδ, H, hH0, heq0, -⟩ := exists_edge_dataA hamp 0
  obtain ⟨ρ, hρ, hρ4, hsI, -⟩ := exists_local_radius hδ
  have hc : Complex.I * ((0 : ℝ) : ℂ) = 0 := by simp
  have hH : DifferentiableOn ℂ H (ball (0 : ℂ) δ) := by rw [hc] at hH0; exact hH0
  have hloc : ∀ ζ : ℂ, ζ ∈ ball (0 : ℂ) δ → ζ ∈ closedStrip → hbarA (aRel A) ζ = H ζ := fun ζ hb hs =>
    hbarA_eq_local hH0 heq0 (by rw [hc]; exact hb) hs
  have hdiff : DifferentiableOn ℂ (fun z => H (sInv z)) (ball (0 : ℂ) ρ) := by
    intro z hz
    have hzn : ‖z‖ < ρ := by simpa using hz
    have hz1 : ‖z‖ < 1 := by linarith
    exact ((hH.differentiableAt (isOpen_ball.mem_nhds (hsI z hzn))).comp z
      (differentiableAt_sInv_ball hz1)).differentiableWithinAt
  have hpoisson : ∀ z ∈ halfDisc, ‖z‖ < ρ → H (sInv z) = lfPoisson (logAmp A) (pCoord z) := by
    intro z hz hzn
    rw [← hbarA_aRel_eq_lfPoisson hA hz, hloc _ (hsI z hzn) (strip_subset_closedStrip (sInv_mem_strip hz))]
  have hGA4 : ∀ z ∈ closure halfDisc \ {Complex.I, -Complex.I}, ‖z‖ < ρ →
      GA4 A z = Complex.exp (H (sInv z)) := by
    intro z hz hzn
    have hs : sInv z ∈ closedStrip :=
      sInv_mem_closedStrip hz.1 (ne_of_mem_diff hz).1 (ne_of_mem_diff hz).2
    unfold GA4
    rw [hloc _ (hsI z hzn) hs]
  have hL0 : H (sInv 0) = 0 := by
    rw [sInv_zero, ← hloc 0 (by simpa using hδ) ⟨by simp, by simp⟩, hbarA_zero_of_amp hamp]
    obtain ⟨lo, hlo, hAlo⟩ := hA.lower
    rw [aRel_zero A hlo hAlo]; simp
  have hreal : ∀ x : ℝ, 0 < x → x < ρ →
      H (sInv (x : ℂ)) = (((lfPoisson (logAmp A) (pCoord (x : ℂ))).re : ℝ) : ℂ) := by
    intro x hx0 hxρ
    have hx4 : x < 1 / 4 := by linarith
    obtain ⟨he0, he1⟩ := epsR_mem hx0 hx4
    have hxh : (x : ℂ) ∈ halfDisc :=
      ⟨by simpa [abs_of_pos hx0] using (by linarith : x < 1), by simpa using hx0⟩
    have hxn : ‖(x : ℂ)‖ < ρ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]; exact hxρ
    rw [hpoisson _ hxh hxn, ← hbarA_aRel_eq_lfPoisson hA hxh, sInv_real]
    exact hbarA_real_im hamp he0 he1
  obtain ⟨t0, t1, t2, t3⟩ := taylor_of_real_segment hρ hdiff
    (f := fun x : ℝ => (lfPoisson (logAmp A) (pCoord (x : ℂ))).re) hreal (lfPoisson_jet hA)
  refine ⟨ρ, hρ, hρ4, fun z => H (sInv z), hdiff, hpoisson, hGA4, ?_, ?_⟩
  · exact hL0
  · have h := isBigO_taylor_four hρ hdiff (c0 := 0) (by simpa using t0) t1 t2 t3
    refine h.congr_left (fun z => ?_)
    ring

end FormalResearch.ModularBootstrap.Mixtures

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.exists_lfPoisson_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.exists_lfPoisson_extension
