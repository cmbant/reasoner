module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Basic

/-!
# Reflection `b ↦ -conj b` and the principal square root; identity theorem from the real axis

Generic complex analysis.

* `eqOn_of_eq_on_real` (**proved**): two holomorphic functions on a connected open set containing `0` that agree at
  all real points of the set agree on the set.
* `neg_conj_cpow_half` (**proved**): `(-conj b)^(1/2) = I * conj (b^(1/2))` for `Im b > 0`.
-/

@[expose] public section

open Complex Filter Metric Set Topology

namespace FormalResearch.ConjSymmetry

/-- Identity theorem, real-axis form. -/
theorem eqOn_of_eq_on_real {S : Set ℂ} (hS : IsPreconnected S) (hSo : IsOpen S) (h0 : (0 : ℂ) ∈ S)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f S) (hg : DifferentiableOn ℂ g S)
    (hreal : ∀ x : ℝ, (x : ℂ) ∈ S → f x = g x) : EqOn f g S := by
  refine (hf.analyticOnNhd hSo).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd hSo) hS h0 ?_
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  refine ht.frequently ?_
  have hev : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), (x : ℂ) ∈ S :=
    mem_nhdsWithin_of_mem_nhds
      ((Complex.continuous_ofReal.continuousAt.tendsto.eventually (hSo.mem_nhds (by simpa using h0))))
  exact (hev.mono fun x hx => hreal x hx).frequently

/-- `(-conj b)^(1/2) = I * conj (b^(1/2))` for `Im b > 0` (principal branch). -/
theorem neg_conj_cpow_half {b : ℂ} (hb : 0 < b.im) :
    (-starRingEnd ℂ b) ^ (1 / 2 : ℂ) = Complex.I * starRingEnd ℂ (b ^ (1 / 2 : ℂ)) := by
  have hb0 : b ≠ 0 := fun h => by rw [h] at hb; simp at hb
  have hnb : -starRingEnd ℂ b ≠ 0 := by simpa using hb0
  have hargpi : b.arg ≠ Real.pi := fun h => by
    have := Complex.arg_eq_pi_iff.mp h
    linarith [this.2]
  have hcim : (starRingEnd ℂ b).im < 0 := by simpa using hb
  have harg : (-starRingEnd ℂ b).arg = Real.pi - b.arg := by
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hcim, Complex.arg_conj, ite_eq_right_iff.mpr (fun h => absurd h hargpi)]; ring
  have hlog : Complex.log (-starRingEnd ℂ b) = Complex.I * Real.pi + starRingEnd ℂ (Complex.log b) := by
    apply Complex.ext
    · simp [Complex.log_re]
    · simp [Complex.log_im, harg]
      ring
  have hI : Complex.exp (Real.pi / 2 * Complex.I) = Complex.I := Complex.exp_pi_div_two_mul_I
  rw [Complex.cpow_def_of_ne_zero hnb, Complex.cpow_def_of_ne_zero hb0, hlog, ← Complex.exp_conj]
  calc Complex.exp ((Complex.I * Real.pi + starRingEnd ℂ (Complex.log b)) * (1 / 2))
      = Complex.exp (Real.pi / 2 * Complex.I) *
          Complex.exp (starRingEnd ℂ (Complex.log b * (1 / 2))) := by
        rw [← Complex.exp_add]
        congr 1
        simp only [map_mul, map_div₀, map_one, map_ofNat]
        ring
    _ = _ := by rw [hI]

end FormalResearch.ConjSymmetry
