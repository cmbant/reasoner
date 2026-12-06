module

public import FormalResearch.SignUncertainty.FctCeMidPos

/-!
# Origin matching: the affine solve for `d` (component (E) of `fct:main-ce`)

`fct:ce-band`, "Origin matching": `d ↦ h_c(0) - ĥ_c(0)` is affine in `d`.  In multiplier terms
`h_c(0) = -(W̃ 1).re`, `ĥ_c(0) = -(W̃ 0).re` for `W̃ = W̃_{-h_c}` (`uct:admiss` (1), (3)), and
`ceWnegh .. d = ceWnegh .. 0 - d W̃_{g₁}` (`ceWnegh_affine`).  `ceOrigin_unique_solve` is the algebraic step of the
paper: if the `g₁`-slope `s = (W̃_{g₁} 0).re - (W̃_{g₁} 1).re` is positive and the `d = 0` defect
`-Δ₀ = (W̃ 0).re - (W̃ 1).re` lies in `[lo·s, hi·s]`, there is exactly one `d ∈ [lo, hi]` with
`(W̃ 1).re = (W̃ 0).re`.  The estimates `s = k(1 + O(c^{-5/6}))` and `-Δ₀ ∈ [½, C] c^{-13/12}` are the
analytic inputs (proved in `FctCeOriginAssemble`: `ceOriginPart`).
-/

@[expose] public section

open Set

namespace FormalResearch.SignUncertainty

/-- `d ↦ ceWnegh .. d` is affine: `ceWnegh .. d = ceWnegh .. 0 - d W̃_{g₁}`. -/
lemma ceWnegh_affine {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) (Wg1 : ℝ → ℂ → ℂ) (B_negh B_hat : ℝ → ℝ)
    (c Kfl K0 K2 d : ℝ) (ζ : ℂ) :
    ceWnegh h Wg1 B_negh B_hat c Kfl K0 K2 d ζ =
      ceWnegh h Wg1 B_negh B_hat c Kfl K0 K2 0 ζ - (d : ℂ) * Wg1 c ζ := by
  unfold ceWnegh
  push_cast
  ring

/-- **The origin defect is affine in `d`** (real parts): `(W̃_d 1).re - (W̃_d 0).re = Δ₀ + d s`. -/
lemma ceWnegh_origin_defect {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) (Wg1 : ℝ → ℂ → ℂ)
    (B_negh B_hat : ℝ → ℝ) (c Kfl K0 K2 d : ℝ) :
    (ceWnegh h Wg1 B_negh B_hat c Kfl K0 K2 d 1).re - (ceWnegh h Wg1 B_negh B_hat c Kfl K0 K2 d 0).re =
      ((ceWnegh h Wg1 B_negh B_hat c Kfl K0 K2 0 1).re - (ceWnegh h Wg1 B_negh B_hat c Kfl K0 K2 0 0).re) +
        d * ((Wg1 c 0).re - (Wg1 c 1).re) := by
  rw [ceWnegh_affine h Wg1 B_negh B_hat c Kfl K0 K2 d 1, ceWnegh_affine h Wg1 B_negh B_hat c Kfl K0 K2 d 0]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- **Origin matching `h_c(0) = ĥ_c(0)` has a unique solution `d ∈ [lo, hi]`** (`fct:ce-band`, "Origin matching";
proved).  Hypotheses: positive `g₁`-slope `s` and the `d = 0` defect `-Δ₀` in `[lo s, hi s]`. -/
theorem ceOrigin_unique_solve {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) (Wg1 : ℝ → ℂ → ℂ)
    (B_negh B_hat : ℝ → ℝ) (c Kfl K0 K2 lo hi : ℝ)
    (hs : 0 < (Wg1 c 0).re - (Wg1 c 1).re)
    (hlo : lo * ((Wg1 c 0).re - (Wg1 c 1).re) ≤
      (ceWnegh h Wg1 B_negh B_hat c Kfl K0 K2 0 0).re - (ceWnegh h Wg1 B_negh B_hat c Kfl K0 K2 0 1).re)
    (hhi : (ceWnegh h Wg1 B_negh B_hat c Kfl K0 K2 0 0).re - (ceWnegh h Wg1 B_negh B_hat c Kfl K0 K2 0 1).re ≤
      hi * ((Wg1 c 0).re - (Wg1 c 1).re)) :
    ∃! d : ℝ, d ∈ Icc lo hi ∧
      (ceWnegh h Wg1 B_negh B_hat c Kfl K0 K2 d 1).re = (ceWnegh h Wg1 B_negh B_hat c Kfl K0 K2 d 0).re := by
  set s := (Wg1 c 0).re - (Wg1 c 1).re with hsdef
  set A := (ceWnegh h Wg1 B_negh B_hat c Kfl K0 K2 0 0).re - (ceWnegh h Wg1 B_negh B_hat c Kfl K0 K2 0 1).re
    with hA
  have key : ∀ d : ℝ, (ceWnegh h Wg1 B_negh B_hat c Kfl K0 K2 d 1).re =
      (ceWnegh h Wg1 B_negh B_hat c Kfl K0 K2 d 0).re ↔ d = A / s := by
    intro d
    have := ceWnegh_origin_defect h Wg1 B_negh B_hat c Kfl K0 K2 d
    rw [eq_div_iff hs.ne']
    constructor
    · intro he; nlinarith only [this, he, hA, hsdef]
    · intro he; nlinarith only [this, he, hA, hsdef]
  refine ⟨A / s, ⟨⟨?_, ?_⟩, (key _).2 rfl⟩, fun d hd => (key d).1 hd.2⟩
  · rw [le_div_iff₀ hs]; exact hlo
  · rw [div_le_iff₀ hs]; exact hhi

/-- info: 'FormalResearch.SignUncertainty.ceOrigin_unique_solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ceOrigin_unique_solve

end FormalResearch.SignUncertainty
