module

public import FormalResearch.ModularBootstrap.Mixtures.JetsRegDetuning
public import FormalResearch.ModularBootstrap.FiveTerm.CombRegularisation
public import FormalResearch.ModularBootstrap.FiveTerm.CombEquality

/-!
# The detuning of `F_ε = m_ε F_*` is `D_ε` (`ctu:common-functional` (3))

For any outer-function datum `OuterDatum W K g₁ G` and `F_* = (1+z²)/G`:

* `coupling_fStar`: the complex phase-locked identity `K(y) F_*(e^{-iψ}) = q(y) F_*(iy)` (`ctu:qy`);
* `detuning_fEps`: `|F_ε(iy) + K(y) F_ε(e^{-iψ})| = D_ε(y) |F_ε(iy)|` for `F_ε = m_ε F_*`, with `D_ε = detEps ε y`.

With `detEps_sub_one_bounds` this gives the two-sided detuning estimates of `ctu:common-functional` (3) for every datum,
in particular for `GoutWA w A` (`goutWA_outerDatum_g1OutWA`).  Proved unconditionally.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real
open FormalResearch.ModularBootstrap.FiveTerm

namespace FormalResearch.ModularBootstrap.Mixtures

section

variable {G : ℂ → ℂ} {g1 : ℝ} {W : ℝ → ℝ} {K : ℝ → ℂ}

/-- **`ctu:qy`, complex form**: `K(y) F_*(e^{-iψ}) = q(y) F_*(iy)`. -/
theorem coupling_fStar (hG : OuterDatum W K g1 G) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    K y * fStar G (starRingEnd ℂ (wPt y)) = (qDet y : ℂ) * fStar G (Complex.I * (y : ℂ)) := by
  obtain ⟨hy0, hy1⟩ := hy
  have hGi : G (Complex.I * (y : ℂ)) ≠ 0 := hG.ne_zero _ (I_mul_mem_cont hy0 hy1)
  have hGw : G (starRingEnd ℂ (wPt y)) ≠ 0 := hG.ne_zero _ (wbar_mem_cont hy0 hy1)
  have hc := hG.coupling y ⟨hy0, hy1⟩
  have h1 := wPt_mul_conj y
  have h2 := Complex.add_conj (wPt y)
  rw [re_wPt] at h2
  have hI : (1 : ℂ) + (Complex.I * (y : ℂ)) ^ 2 = ((1 - y ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [mul_pow, Complex.I_sq]; ring
  have hy2 : (1 + (y : ℂ) ^ 2) ≠ 0 := by
    have : (1 + y ^ 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  unfold fStar qDet
  rw [hI]
  push_cast at h2 hc ⊢
  rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff hGw hGi]
  linear_combination (norm := (field_simp; ring))
    ((1 + starRingEnd ℂ (wPt y) ^ 2)) * hc +
    (G (starRingEnd ℂ (wPt y)) * (2 * (y : ℂ) ^ 2 / (1 + (y : ℂ) ^ 2)) * starRingEnd ℂ (wPt y)) * h1 +
    (G (starRingEnd ℂ (wPt y)) * (2 * (y : ℂ) ^ 2 / (1 + (y : ℂ) ^ 2))) * h2

/-- **`ctu:common-functional` (3), the detuning of `F_ε = m_ε F_*` is `D_ε`**:
`|F_ε(iy) + K(y) F_ε(e^{-iψ})| = D_ε(y) |F_ε(iy)|` for every datum. -/
theorem detuning_fEps (hG : OuterDatum W K g1 G) {y ε : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    ‖mEps ε (Complex.I * (y : ℂ)) * fStar G (Complex.I * (y : ℂ)) +
        K y * (mEps ε (starRingEnd ℂ (wPt y)) * fStar G (starRingEnd ℂ (wPt y)))‖ =
      detEps ε y * ‖mEps ε (Complex.I * (y : ℂ)) * fStar G (Complex.I * (y : ℂ))‖ := by
  have hc := coupling_fStar hG hy
  have hu : mEps ε (Complex.I * (y : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have e : mEps ε (Complex.I * (y : ℂ)) * fStar G (Complex.I * (y : ℂ)) +
      K y * (mEps ε (starRingEnd ℂ (wPt y)) * fStar G (starRingEnd ℂ (wPt y))) =
      (mEps ε (Complex.I * (y : ℂ)) * fStar G (Complex.I * (y : ℂ))) *
        (1 + (qDet y : ℂ) * (mEps ε (starRingEnd ℂ (wPt y)) / mEps ε (Complex.I * (y : ℂ)))) := by
    have : K y * (mEps ε (starRingEnd ℂ (wPt y)) * fStar G (starRingEnd ℂ (wPt y))) =
        mEps ε (starRingEnd ℂ (wPt y)) * (K y * fStar G (starRingEnd ℂ (wPt y))) := by ring
    rw [this, hc]
    field_simp
  rw [e, norm_mul, mul_comm]
  rfl

end

end FormalResearch.ModularBootstrap.Mixtures

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.coupling_fStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.coupling_fStar

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.detuning_fEps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.detuning_fEps
