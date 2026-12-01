module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Extending a locally `C^n` real function to a globally `C^n` one by a bump cutoff

Generic helper.  If `f : ℝ → ℝ` is `C^n` at every point of the open interval `(c - ρ, c + ρ)` (no condition elsewhere,
`f` may be junk outside) and `[u, v] ⊆ (c - ρ, c + ρ)` is compact, then `g = φ f` with `φ` a Mathlib `ContDiffBump` equal to
`1` near `[u, v]` and supported in `(c - ρ, c + ρ)` is `C^n` on all of `ℝ` and agrees with `f` on a neighbourhood of each point
of `[u, v]` (so also `deriv g = deriv f` there).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ContDiff

namespace FormalResearch.Analysis

/-- **Bump extension.**  Class: proved. -/
theorem exists_contDiff_extend {n : ℕ∞} {f : ℝ → ℝ} {c ρ u v : ℝ} (hρ : 0 < ρ)
    (hf : ∀ x : ℝ, |x - c| < ρ → ContDiffAt ℝ n f x) (hu : c - ρ < u) (huv : u ≤ v) (hv : v < c + ρ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ n g ∧ ∀ x ∈ Icc u v, g =ᶠ[𝓝 x] f := by
  set ρ₁ : ℝ := max |u - c| |v - c| with hρ₁
  have hρ₁0 : 0 ≤ ρ₁ := le_max_of_le_left (abs_nonneg _)
  have hu' : |u - c| < ρ := by rw [abs_lt]; constructor <;> linarith
  have hv' : |v - c| < ρ := by rw [abs_lt]; constructor <;> linarith
  have hρ₁ρ : ρ₁ < ρ := max_lt hu' hv'
  set rIn : ℝ := (ρ₁ + ρ) / 2 with hrIn
  set rOut : ℝ := (rIn + ρ) / 2 with hrOut
  have hrIn0 : 0 < rIn := by rw [hrIn]; linarith
  have hrInOut : rIn < rOut := by rw [hrOut]; linarith
  have hrOutρ : rOut < ρ := by rw [hrOut, hrIn]; linarith
  let φ : ContDiffBump c := ⟨rIn, rOut, hrIn0, hrInOut⟩
  refine ⟨fun y => φ y * f y, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : |y - c| < ρ
    · exact φ.contDiffAt.mul (hf y hy)
    · have hy' : rOut < dist y c := by
        rw [Real.dist_eq]; push Not at hy; linarith
      have hev : ∀ᶠ z in 𝓝 y, rOut < dist z c :=
        (continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds hy')
      have h0 : (fun z => φ z * f z) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [hev] with z hz
        have : φ z = 0 := φ.zero_of_le_dist hz.le
        simp [this]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  · intro x hx
    have hxd : |x - c| ≤ ρ₁ := by
      rw [abs_le]
      constructor
      · have h1 : -|u - c| ≤ u - c := neg_abs_le _
        have h2 : |u - c| ≤ ρ₁ := le_max_left _ _
        linarith [hx.1]
      · have h1 : v - c ≤ |v - c| := le_abs_self _
        have h2 : |v - c| ≤ ρ₁ := le_max_right _ _
        linarith [hx.2]
    have hxb : x ∈ ball c φ.rIn := by
      rw [mem_ball, Real.dist_eq]
      show |x - c| < rIn
      rw [hrIn]; linarith
    filter_upwards [φ.eventuallyEq_one_of_mem_ball hxb] with z hz
    simp [hz]

/-- info: 'FormalResearch.Analysis.exists_contDiff_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_contDiff_extend

end FormalResearch.Analysis
