module

public import FormalResearch.ModularBootstrap.Spin.SpinZMultiplierCauchy
public import FormalResearch.ModularBootstrap.Spin.SpinZSeriesInversion

/-!
# SPIN-Z: `M^{-1} M = 1` for the exponential multipliers (`isl:eq-H3`, `isl:H2`(2))

For an entire symbol `P` and `a` real, the Taylor coefficients `m_n = multCoeff a P n` of
`M = exp(a P)` and `m_k^{(-1)} = multCoeff (-a) P k` of `M^{-1} = exp(-a P)` satisfy
`sum_{k + n = m} m_k^{(-1)} m_n = delta_{m,0}`.  Together with `multiplier_inversion`
(`SpinZSeriesInversion`) and the Cauchy bounds `multCoeff_cauchy` this is the content of the proof of
`isl:eq-H28`, apart from the sup bound on `H^{(8)}`.
-/

@[expose] public section

open Complex Finset

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- **`M^{-1} M = 1`** (coefficient form). -/
theorem multCoeff_convolution {a : ℝ} {P : ℂ → ℂ} (hP : Differentiable ℂ P) (m : ℕ) :
    ∑ kl ∈ antidiagonal m, multCoeff (-a) P kl.1 * multCoeff a P kl.2 = if m = 0 then 1 else 0 := by
  set f : ℂ → ℂ := fun q => Complex.exp (((-a : ℝ) : ℂ) * P q) with hf
  set g : ℂ → ℂ := fun q => Complex.exp ((a : ℂ) * P q) with hg
  have hfg : (f * g) = fun _ => (1 : ℂ) := by
    funext q
    simp only [hf, hg, Pi.mul_apply, ← Complex.exp_add]
    push_cast
    ring_nf
    simp
  have hfc : ContDiffAt ℂ m f 0 := by
    have : Differentiable ℂ f := by simp only [hf]; fun_prop
    exact this.contDiff.contDiffAt
  have hgc : ContDiffAt ℂ m g 0 := by
    have : Differentiable ℂ g := by simp only [hg]; fun_prop
    exact this.contDiff.contDiffAt
  have hL := iteratedDeriv_mul (n := m) (x := (0 : ℂ)) hfc hgc
  rw [hfg, iteratedDeriv_const] at hL
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun k l => multCoeff (-a) P k * multCoeff a P l)]
  have hterm : ∀ i ∈ range (m + 1), multCoeff (-a) P i * multCoeff a P (m - i) =
      (m.choose i * iteratedDeriv i f 0 * iteratedDeriv (m - i) g 0) / m.factorial := by
    intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hch : (m.choose i : ℂ) * i.factorial * (m - i).factorial = m.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
    have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
    have h2 : ((m - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have h3 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
    unfold multCoeff
    rw [eq_div_iff h3, ← hch]
    field_simp
    simp only [hf, hg]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← hL]
  split_ifs with h
  · subst h; simp
  · simp

/-- **`isl:eq-H28`** (Fubini form): for an entire symbol `P`, absolutely summable coefficient sequences
of `M = exp(a P)` and `M^{-1} = exp(-a P)` and a bounded sequence `H`,
`sum_k m_k^{(-1)} (sum_n m_n H_{k+n}) = H_0`. -/
theorem multiplier_inversion_exp {a : ℝ} {P : ℂ → ℂ} (hP : Differentiable ℂ P) {H : ℕ → ℂ} {B : ℝ}
    (hB : ∀ n, ‖H n‖ ≤ B) (hinv : Summable fun k => ‖multCoeff (-a) P k‖)
    (hfwd : Summable fun n => ‖multCoeff a P n‖) :
    ∑' k, multCoeff (-a) P k * ∑' n, multCoeff a P n * H (k + n) = H 0 :=
  multiplier_inversion hB hinv hfwd (multCoeff_convolution hP)

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.multCoeff_convolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.multCoeff_convolution

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.multiplier_inversion_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.multiplier_inversion_exp

end FormalResearch.ModularBootstrap.Spin.SpinZ
