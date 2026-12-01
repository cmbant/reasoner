module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEdgeReal

/-!
# Exact comparison of the upper amplitude with `B0raw` on the real edge (C11 (2), `cts:regI-vdC`)

For the amplitude `B` of `upperCfu_amplitude_factor`, on real `s > 0` with `V(s; a) = v > 0` real:

`B(s) = B0raw(s; a) · ρ · conj(e^{F(b)} (1 + ε_H(k b))) · e^{i s (ψ_0(a) - ψ)}`,   `b = v + i/2`,

with the *regulariser quotient*
`ρ = (s + iσ)^{1/2} / s^{1/2} · conj((1 - (1-δ) ζ_D(b))^{-1/2} (1 - ζ_D(b))^{1/2})`.
This is an identity (no estimate): it factors the difference between the exact amplitude and its `δ → 0`,
`k → ∞`, `F → 0`, `ψ → ψ_0` limit into the four visible factors.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Hankel

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

/-- The regulariser quotient `ρ_δ(s)` at the real-edge point `b`, with `ζ = ζ_D(b)`. -/
noncomputable def regQuot (δ σ s : ℝ) (b : ℂ) : ℂ :=
  ((s : ℂ) + σ * Complex.I) ^ (1 / 2 : ℂ) / ((√s : ℝ) : ℂ) *
    starRingEnd ℂ ((1 - ((1 - δ : ℝ) : ℂ) * zetaD b) ^ (-(1 / 2 : ℂ)) * (1 - zetaD b) ^ (1 / 2 : ℂ))

/-- **Exact factorisation of the amplitude through `B0raw`** (see the module docstring).  Class: proved. -/
theorem amplitude_eq_B0raw_mul {δ k ψ σ s v a : ℝ} {F : ℂ → ℂ} {B : ℂ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) (hs : 0 < s) (hv : 0 < v)
    (hV : virV (s : ℂ) (a : ℂ) = (v : ℂ))
    (hθ : virThetaOutC (v : ℂ) = (thetaOut (lowerY (Upper.Saddle.edgeF v)) : ℂ))
    (hrel : B * ((s : ℂ) + σ * Complex.I) ^ (-(1 / 2 : ℂ)) =
      starRingEnd ℂ (upperAmp δ F k (virV (s : ℂ) (a : ℂ) + Complex.I / 2)) *
        deriv (fun t => virV t (a : ℂ)) (s : ℂ) * Complex.exp (-(Complex.I * ψ * s))) :
    B = B0raw (s : ℂ) (a : ℂ) * regQuot δ σ s ((v : ℂ) + Complex.I / 2) *
      starRingEnd ℂ (Complex.exp (F ((v : ℂ) + Complex.I / 2)) *
        (1 + hankelEps ((k : ℂ) * ((v : ℂ) + Complex.I / 2)))) *
      Complex.exp (Complex.I * s * (virPsi 0 (a : ℂ) - ψ)) := by
  set b : ℂ := (v : ℂ) + Complex.I / 2 with hbdef
  set ζ : ℂ := zetaD b with hζ
  have hδ4 : δ < 1 / 4 := by linarith
  have hη0 : 0 < etaDelta δ := (etaDelta_mem hδ0 hδ4).1
  have hb16 : b ∈ bandUpper (1 / 16) := by
    change |b.im - 1 / 2| < 1 / 16; simp [hbdef]
  have hbη : b.im < 1 / 2 + etaDelta δ := by simp [hbdef]; linarith
  have hb0 : 0 < b.im := by simp [hbdef]
  have hup := upperAmp_eq hδ0 hδ1 F k hb16 hbη
  rw [hV] at hrel
  -- the point `s + σ i` is nonzero
  have hsσ : (s : ℂ) + σ * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hcancel : ((s : ℂ) + σ * Complex.I) ^ (1 / 2 : ℂ) * ((s : ℂ) + σ * Complex.I) ^ (-(1 / 2 : ℂ)) = 1 := by
    rw [Complex.cpow_neg, mul_inv_cancel₀]
    rw [Complex.cpow_def_of_ne_zero hsσ]; exact Complex.exp_ne_zero _
  have hB : B = ((s : ℂ) + σ * Complex.I) ^ (1 / 2 : ℂ) *
      (starRingEnd ℂ (upperAmp δ F k b) * deriv (fun t => virV t (a : ℂ)) (s : ℂ) *
        Complex.exp (-(Complex.I * ψ * s))) := by
    rw [← hrel]
    linear_combination (-B) * hcancel
  -- `E = ampFix b b^{1/2} (1 - ζ)^{-1/2}`
  set E : ℂ := ampFix b * b ^ (1 / 2 : ℂ) * (1 - ζ) ^ (-(1 / 2 : ℂ)) with hEdef
  have hE' : B0raw (s : ℂ) (a : ℂ) = starRingEnd ℂ E * ((√s : ℝ) : ℂ) *
      deriv (fun σ => virV σ (a : ℂ)) (s : ℂ) * Complex.exp (-(Complex.I * (s : ℂ) * virPsi 0 (a : ℂ))) :=
    B0raw_eq_of_edge hs hv hV hθ
  have hne1 : ζ ≠ 1 := by
    intro h
    have hzb : ζ = starRingEnd ℂ (wPt (lowerY (Upper.Saddle.edgeF v))) := by
      have := zetaD_edge_eq_conj_wPt (lowerY_edgeF_mem hv)
      rw [(edge_chart_real hv).1] at this
      exact this
    have him := congrArg Complex.im h
    rw [hzb] at him
    simp only [Complex.conj_im, Complex.one_im, im_wPt] at him
    have hy := lowerY_edgeF_mem hv
    have hpos : 0 < 2 * lowerY (Upper.Saddle.edgeF v) / (1 + lowerY (Upper.Saddle.edgeF v) ^ 2) :=
      div_pos (by linarith [hy.1]) (by positivity)
    linarith
  have h1sub_ne : 1 - ζ ≠ 0 := sub_ne_zero.mpr hne1.symm
  have hh : (1 - ζ) ^ (1 / 2 : ℂ) * (1 - ζ) ^ (-(1 / 2 : ℂ)) = 1 := by
    rw [Complex.cpow_neg, mul_inv_cancel₀]
    rw [Complex.cpow_def_of_ne_zero h1sub_ne]; exact Complex.exp_ne_zero _
  have hamp : ampFix b * b ^ (1 / 2 : ℂ) = E * (1 - ζ) ^ (1 / 2 : ℂ) := by
    rw [hEdef]; linear_combination (-(ampFix b * b ^ (1 / 2 : ℂ))) * hh
  have hs0 : ((√s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne'
  rw [hE', hB, hup]
  unfold regQuot
  have hexpψ : Complex.exp (Complex.I * s * (virPsi 0 (a : ℂ) - ψ)) *
      Complex.exp (-(Complex.I * (s : ℂ) * virPsi 0 (a : ℂ))) = Complex.exp (-(Complex.I * ψ * s)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e1 : ampFix b * Complex.exp (F b) * b ^ (1 / 2 : ℂ) * (1 + hankelEps ((k : ℂ) * b)) =
      (E * (1 - ζ) ^ (1 / 2 : ℂ)) * (Complex.exp (F b) * (1 + hankelEps ((k : ℂ) * b))) := by
    rw [← hamp]; ring
  rw [e1, ← hexpψ]
  simp only [map_mul, ← hζ]
  field_simp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.amplitude_eq_B0raw_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms amplitude_eq_B0raw_mul

end FormalResearch.ModularBootstrap.FiveTerm
