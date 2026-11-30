module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A global model amplitude from a local one by a continuous cutoff (S5 of the C11 tail estimate)

C11 (2), `cts:regI-vdC`.  **Proved.**  The full-line theorem `upperIbp_c11_tail_fullLine` needs a *global* continuous amplitude `G`
on the line `Im s = d` with polynomial growth that equals the true `s`-chart amplitude `g` on `|x| ≤ s₁`.  The true amplitude is
only controlled on a bounded part of the line, so `G` is the explicit model `m` (global, polynomial growth) corrected on
`|x| ≤ 3 s₁/2` by the cutoff difference `χ (g - m)`, `χ` the piecewise-linear cutoff equal to `1` on `|x| ≤ s₁` and `0` on
`|x| ≥ 3 s₁/2`; the argument of `g - m` is clamped to `[-3 s₁/2, 3 s₁/2]`, so no information about `g` outside is used.
-/

@[expose] public section

open Complex Set

namespace FormalResearch.ModularBootstrap.FiveTerm

noncomputable section

/-- The cutoff `χ(x) = max 0 (min 1 (3 - 2|x|/s₁))`: `1` on `|x| ≤ s₁`, `0` on `|x| ≥ 3 s₁/2`. -/
def cutoffChi (s₁ x : ℝ) : ℝ := max 0 (min 1 (3 - 2 * |x| / s₁))

/-- The clamp to `[-3 s₁/2, 3 s₁/2]`. -/
def cutoffClamp (s₁ x : ℝ) : ℝ := max (-(3 * s₁ / 2)) (min (3 * s₁ / 2) x)

lemma continuous_cutoffChi (s₁ : ℝ) : Continuous (cutoffChi s₁) := by
  unfold cutoffChi; fun_prop

lemma continuous_cutoffClamp (s₁ : ℝ) : Continuous (cutoffClamp s₁) := by
  unfold cutoffClamp; fun_prop

lemma cutoffChi_nonneg (s₁ x : ℝ) : 0 ≤ cutoffChi s₁ x := le_max_left _ _

lemma cutoffChi_le_one (s₁ x : ℝ) : cutoffChi s₁ x ≤ 1 := by
  unfold cutoffChi
  exact max_le zero_le_one (min_le_left _ _)

lemma cutoffChi_eq_one {s₁ x : ℝ} (hs : 0 < s₁) (hx : |x| ≤ s₁) : cutoffChi s₁ x = 1 := by
  unfold cutoffChi
  have h : 1 ≤ 3 - 2 * |x| / s₁ := by
    have : |x| / s₁ ≤ 1 := (div_le_one hs).mpr hx
    have e : 2 * |x| / s₁ = 2 * (|x| / s₁) := by ring
    rw [e]; linarith only [this]
  rw [min_eq_left h]
  exact max_eq_right zero_le_one

lemma cutoffChi_eq_zero {s₁ x : ℝ} (hs : 0 < s₁) (hx : 3 * s₁ / 2 ≤ |x|) : cutoffChi s₁ x = 0 := by
  unfold cutoffChi
  have h : 3 - 2 * |x| / s₁ ≤ 0 := by
    have : 3 / 2 ≤ |x| / s₁ := by rw [le_div_iff₀ hs]; linarith only [hx]
    have e : 2 * |x| / s₁ = 2 * (|x| / s₁) := by ring
    rw [e]; linarith only [this]
  have h1 : min 1 (3 - 2 * |x| / s₁) = 3 - 2 * |x| / s₁ := min_eq_right (by linarith only [h])
  rw [h1]
  exact max_eq_left h

lemma cutoffClamp_mem (s₁ x : ℝ) (hs : 0 < s₁) : cutoffClamp s₁ x ∈ Icc (-(3 * s₁ / 2)) (3 * s₁ / 2) := by
  unfold cutoffClamp
  refine ⟨le_max_left _ _, max_le (by linarith only [hs]) (min_le_left _ _)⟩

lemma cutoffClamp_eq {s₁ x : ℝ} (hx : |x| ≤ 3 * s₁ / 2) : cutoffClamp s₁ x = x := by
  unfold cutoffClamp
  have h := abs_le.mp hx
  rw [min_eq_right h.2, max_eq_right h.1]

/-- **Global model amplitude with a local correction.**  Class: proved.  For a continuous global model `m` with polynomial growth
and an amplitude `g` continuous and bounded on `|x| ≤ 3 s₁/2` of the line `Im s = d`, there is a global continuous `G` with
polynomial growth that equals `g` on `|x| ≤ s₁`, equals `m` on `|x| ≥ 3 s₁/2`, and satisfies `‖G - m‖ ≤ W_g + W_m (1 + (3 s₁/2)²)`. -/
theorem exists_cutoff_extension {m g : ℂ → ℂ} {s₁ d Wm Wg : ℝ} (hs : 0 < s₁) (hWm : 0 ≤ Wm)
    (hmc : Continuous fun x : ℝ => m ((x : ℂ) + (d : ℂ) * Complex.I))
    (hmb : ∀ x : ℝ, ‖m ((x : ℂ) + (d : ℂ) * Complex.I)‖ ≤ Wm * (1 + x ^ 2))
    (hgc : ContinuousOn (fun x : ℝ => g ((x : ℂ) + (d : ℂ) * Complex.I)) (Icc (-(3 * s₁ / 2)) (3 * s₁ / 2)))
    (hgb : ∀ x ∈ Icc (-(3 * s₁ / 2)) (3 * s₁ / 2), ‖g ((x : ℂ) + (d : ℂ) * Complex.I)‖ ≤ Wg) :
    ∃ G : ℂ → ℂ, Continuous (fun x : ℝ => G ((x : ℂ) + (d : ℂ) * Complex.I)) ∧
      (∀ x : ℝ, ‖G ((x : ℂ) + (d : ℂ) * Complex.I)‖ ≤ (2 * Wm * (1 + (3 * s₁ / 2) ^ 2) + Wg) * (1 + x ^ 2)) ∧
      (∀ x : ℝ, |x| ≤ s₁ → G ((x : ℂ) + (d : ℂ) * Complex.I) = g ((x : ℂ) + (d : ℂ) * Complex.I)) ∧
      (∀ x : ℝ, 3 * s₁ / 2 ≤ |x| → G ((x : ℂ) + (d : ℂ) * Complex.I) = m ((x : ℂ) + (d : ℂ) * Complex.I)) ∧
      (∀ x : ℝ, ‖G ((x : ℂ) + (d : ℂ) * Complex.I) - m ((x : ℂ) + (d : ℂ) * Complex.I)‖ ≤
        Wg + Wm * (1 + (3 * s₁ / 2) ^ 2)) := by
  set b : ℝ := 3 * s₁ / 2 with hb
  have hb0 : 0 < b := by rw [hb]; linarith only [hs]
  let Δ : ℝ → ℂ := fun x => g ((cutoffClamp s₁ x : ℂ) + (d : ℂ) * Complex.I) -
    m ((cutoffClamp s₁ x : ℂ) + (d : ℂ) * Complex.I)
  have hΔc : Continuous Δ := by
    have h1 : Continuous fun x : ℝ => g ((cutoffClamp s₁ x : ℂ) + (d : ℂ) * Complex.I) :=
      hgc.comp_continuous (continuous_cutoffClamp s₁) (fun x => cutoffClamp_mem s₁ x hs)
    have h2 : Continuous fun x : ℝ => m ((cutoffClamp s₁ x : ℂ) + (d : ℂ) * Complex.I) :=
      hmc.comp (continuous_cutoffClamp s₁)
    exact h1.sub h2
  have hΔb : ∀ x : ℝ, ‖Δ x‖ ≤ Wg + Wm * (1 + b ^ 2) := by
    intro x
    have hmem := cutoffClamp_mem s₁ x hs
    have h1 := hgb _ hmem
    have h2 := hmb (cutoffClamp s₁ x)
    have hcl : (cutoffClamp s₁ x) ^ 2 ≤ b ^ 2 :=
      sq_le_sq' (by rw [hb]; linarith only [hmem.1]) (by rw [hb]; linarith only [hmem.2])
    calc ‖Δ x‖ ≤ ‖g ((cutoffClamp s₁ x : ℂ) + (d : ℂ) * Complex.I)‖ +
          ‖m ((cutoffClamp s₁ x : ℂ) + (d : ℂ) * Complex.I)‖ := norm_sub_le _ _
      _ ≤ Wg + Wm * (1 + b ^ 2) := by
          have : Wm * (1 + (cutoffClamp s₁ x) ^ 2) ≤ Wm * (1 + b ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith only [hcl]) hWm
          linarith only [h1, h2, this]
  refine ⟨fun z => m z + ((cutoffChi s₁ z.re : ℝ) : ℂ) * Δ z.re, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_self, add_zero]
    exact hmc.add ((Complex.continuous_ofReal.comp (continuous_cutoffChi s₁)).mul hΔc)
  · intro x
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_self, add_zero]
    have h1 := hmb x
    have h2 : ‖((cutoffChi s₁ x : ℝ) : ℂ) * Δ x‖ ≤ Wg + Wm * (1 + b ^ 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoffChi_nonneg s₁ x)]
      calc cutoffChi s₁ x * ‖Δ x‖ ≤ 1 * (Wg + Wm * (1 + b ^ 2)) :=
            mul_le_mul (cutoffChi_le_one s₁ x) (hΔb x) (norm_nonneg _) zero_le_one
        _ = Wg + Wm * (1 + b ^ 2) := one_mul _
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hWg : 0 ≤ Wg := (norm_nonneg _).trans (hgb 0 ⟨by linarith only [hb0], hb0.le⟩)
    have hA : 0 ≤ Wm * (1 + b ^ 2) := by positivity
    calc ‖m ((x : ℂ) + (d : ℂ) * Complex.I) + ((cutoffChi s₁ x : ℝ) : ℂ) * Δ x‖
        ≤ ‖m ((x : ℂ) + (d : ℂ) * Complex.I)‖ + ‖((cutoffChi s₁ x : ℝ) : ℂ) * Δ x‖ := norm_add_le _ _
      _ ≤ Wm * (1 + x ^ 2) + (Wg + Wm * (1 + b ^ 2)) := add_le_add h1 h2
      _ ≤ (2 * Wm * (1 + b ^ 2) + Wg) * (1 + x ^ 2) := by
          have e1 : Wm * (1 + x ^ 2) ≤ Wm * (1 + b ^ 2) * (1 + x ^ 2) := by
            have : 1 ≤ 1 + b ^ 2 := by linarith only [sq_nonneg b]
            nlinarith only [mul_le_mul_of_nonneg_left this hWm, hx2, hWm]
          nlinarith only [e1, hx2, hA, hWg]
  · intro x hx
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_self, add_zero]
    have hx' : |x| ≤ b := by rw [hb]; linarith only [hx, hs]
    rw [cutoffChi_eq_one hs hx]
    simp only [Δ, cutoffClamp_eq hx', Complex.ofReal_one, one_mul]
    ring
  · intro x hx
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_self, add_zero]
    rw [cutoffChi_eq_zero hs hx]
    simp
  · intro x
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_self, add_zero, add_sub_cancel_left]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoffChi_nonneg s₁ x)]
    calc cutoffChi s₁ x * ‖Δ x‖ ≤ 1 * (Wg + Wm * (1 + b ^ 2)) :=
          mul_le_mul (cutoffChi_le_one s₁ x) (hΔb x) (norm_nonneg _) zero_le_one
      _ = Wg + Wm * (1 + b ^ 2) := one_mul _

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.exists_cutoff_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_cutoff_extension

end

end FormalResearch.ModularBootstrap.FiveTerm
