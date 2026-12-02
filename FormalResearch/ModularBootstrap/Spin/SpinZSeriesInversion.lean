module

public import Mathlib

/-!
# SPIN-Z: inversion of a power-series multiplier on a bounded sequence (`isl:eq-H28`, Fubini step)

Paper II, `spinning_integer_multipliers.tex`, `isl:H2`(2): from `M^{-1} M = 1`, i.e.
`sum_{k+n=m} m_k^{(-1)} m_n = delta_{m,0}`, absolute summability of both coefficient sequences and a
bounded sequence `H_m`, Fubini gives
`sum_k m_k^{(-1)} (sum_n m_n H_{k+n}) = H_0`.  Generic: no property of `zeta` or of `H` is used.
-/

@[expose] public section

open Finset

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- **Multiplier inversion** (`isl:eq-H28`, the Fubini step). -/
theorem multiplier_inversion {a b H : ℕ → ℂ} {B : ℝ} (hB : ∀ n, ‖H n‖ ≤ B)
    (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖)
    (hconv : ∀ m, ∑ kl ∈ antidiagonal m, a kl.1 * b kl.2 = if m = 0 then 1 else 0) :
    ∑' k, a k * ∑' n, b n * H (k + n) = H 0 := by
  set F : ℕ × ℕ → ℂ := fun p => a p.1 * b p.2 * H (p.1 + p.2) with hF
  have hS : Summable F := by
    refine Summable.of_norm_bounded
      (g := fun p : ℕ × ℕ => B * (‖a p.1‖ * ‖b p.2‖)) ?_ (fun p => ?_)
    · exact (Summable.mul_of_nonneg ha hb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).mul_left B
    · simp only [hF, norm_mul]
      calc ‖a p.1‖ * ‖b p.2‖ * ‖H (p.1 + p.2)‖ ≤ ‖a p.1‖ * ‖b p.2‖ * B :=
            mul_le_mul_of_nonneg_left (hB _) (by positivity)
        _ = B * (‖a p.1‖ * ‖b p.2‖) := by ring
  have h1 : ∀ k, a k * ∑' n, b n * H (k + n) = ∑' n, F (k, n) := by
    intro k
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [hF]; ring
  simp_rw [h1]
  rw [← hS.tsum_prod]
  rw [← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq F]
  have hS' : Summable fun x : (Σ n : ℕ, antidiagonal n) => F ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)) x) :=
    (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).summable_iff.mpr hS
  rw [hS'.tsum_sigma' (fun n => (hasSum_fintype _).summable)]
  have h2 : ∀ n : ℕ, ∑' x : antidiagonal n, F ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)) ⟨n, x⟩)
      = if n = 0 then H 0 else 0 := by
    intro n
    rw [tsum_fintype]
    have : ∀ x : antidiagonal n, F ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)) ⟨n, x⟩)
        = a (x : ℕ × ℕ).1 * b (x : ℕ × ℕ).2 * H n := by
      intro x
      have hx := (mem_antidiagonal.mp x.2)
      simp only [hF, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply, hx]
    simp_rw [this]
    rw [Finset.sum_coe_sort (antidiagonal n) (fun x : ℕ × ℕ => a x.1 * b x.2 * H n),
      ← Finset.sum_mul, hconv n]
    split_ifs with h
    · subst h; simp
    · simp
  simp_rw [h2]
  simp

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.multiplier_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.multiplier_inversion

end FormalResearch.ModularBootstrap.Spin.SpinZ
