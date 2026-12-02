module

public import FormalResearch.SignUncertainty.CeHankelDefs
public import FormalResearch.SignUncertainty.FctMainHankelDefs
public import FormalResearch.SignUncertainty.HankelInversion

/-!
# Cohn--Elkies lift of a strip multiplier (component (E) of `fct:main-ce`)

`ceFeasible_of_strip`: the Cohn--Elkies analogue of `hankel_feasible_of_strip`.  A strip multiplier `W̃ = W̃_{-h_c}`
(`StripAdmissFullData (1/2)`, `uct:admiss`) with matched origin values `(W̃ 1).re = (W̃ 0).re`, vacuum `(W̃ 0).re < 0`,
`f_W ≥ 0` on `[T, ∞)` (`-h_c ≥ 0`) and `f_{W̃(1-·)} ≤ 0` on `[0, ∞)` (`ĥ_c ≥ 0`, as
`W̃_{ĥ_c}(ζ) = -W̃_{-h_c}(1-ζ)`) gives `IsHankelCEFeasible c T (-f_W) (-f_{W̃(1-·)})`, i.e. the pair
`(h_c, ĥ_c)`.  Both Hankel identities come from `uct_admiss_full` (3) applied to `W̃` and to its reflection, so no
integrality of `c` is used.
-/

@[expose] public section

open Set MeasureTheory

namespace FormalResearch.SignUncertainty

/-- **Lift of an admissible multiplier to a Cohn--Elkies Hankel pair** (proved; `uct:admiss` (1)-(3)).  With
`h = -f_W`, `g = -f_{W̃(1-·)}` (`g = ĥ_c`). -/
theorem ceFeasible_of_strip {c T : ℝ} {W : ℂ → ℂ} (hc : 2 ≤ c)
    (hW : StripAdmissFullData (1 / 2) W) (hT : 0 ≤ T)
    (horig : (W 1).re = (W 0).re) (hvac : (W 0).re < 0)
    (hpos : ∀ Δ : ℝ, T ≤ Δ → 0 ≤ admissF c W Δ)
    (hhat : ∀ Δ : ℝ, 0 ≤ Δ → admissF c (fun ζ => W (1 - ζ)) Δ ≤ 0) :
    IsHankelCEFeasible c T (fun Δ => -admissF c W Δ) (fun Δ => -admissF c (fun ζ => W (1 - ζ)) Δ) := by
  obtain ⟨⟨_, _, hcont, h0, _⟩, ⟨_, _, hint, _⟩, ⟨_, hhank, _, _, hWr, _⟩⟩ :=
    uct_admiss_full hc (by norm_num) (by norm_num) hW
  obtain ⟨⟨_, _, hcont', h0', _⟩, ⟨_, _, hint', _⟩, ⟨_, hhank', _, _, _, _⟩⟩ :=
    uct_admiss_full hc (by norm_num) (by norm_num) hWr
  have hWW : (fun ζ : ℂ => (fun ζ : ℂ => W (1 - ζ)) (1 - ζ)) = W := by
    funext ζ; simp
  have hneg : ∀ (F : ℝ → ℝ) (Δ : ℝ),
      besselHankelTransform c (fun Δ => -F Δ) Δ = -besselHankelTransform c F Δ := by
    intro F Δ
    have e : (fun Δ => -F Δ) = fun Δ => (-1 : ℝ) * F Δ := by funext x; ring
    rw [e, besselHankelTransform_smul]; ring
  refine ⟨hcont.neg, hcont'.neg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hT⟩
  · simpa [neg_mul] using hint.neg
  · simpa [neg_mul] using hint'.neg
  · intro Δ hΔ
    rw [hneg, hhank Δ hΔ]
  · intro Δ hΔ
    rw [hneg, hhank' Δ hΔ, hWW]
  · simp only [h0, h0', horig, sub_self]
  · simp only [h0']
    simp only [sub_self]
    linarith
  · intro Δ hΔ
    linarith [hhat Δ hΔ]
  · intro Δ hΔ
    linarith [hpos Δ hΔ]

/-- info: 'FormalResearch.SignUncertainty.ceFeasible_of_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ceFeasible_of_strip

end FormalResearch.SignUncertainty
