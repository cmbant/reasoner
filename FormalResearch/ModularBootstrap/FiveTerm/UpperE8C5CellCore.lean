module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5CellAlg

/-!
# FIVE-U package E8, part 90: the core of the cell estimate (step C5.3 (3), pure real algebra)

`cell_core`: with `Π = Q · Prod (1+R)/G`, `Q = η² t²/q²` (so `Q = ε_n²`, `ε_n = (t'/χ̃')η xj1`, `q = χ̃'/xj1`), `σ = κ s_Ai'(n)`,
`|t - σ| ≤ xσ`, `|q - 1| ≤ y`, `|v - σ| ≤ zσ` (`v = 1/Ai'(a_n)²`), `W = Q/σ²` and the comb bound
`|log Prod - 2 log S(√W)| ≤ E_c`, `|R| ≤ r`: then `|Π - v²η²S(η)²/G| ≤ 2Λ v²η²S(η)²/G` with
`Λ = 4(x+y+z) + 16π(x+y)η + E_c + 2r`, as soon as `Λ ≤ 1` (`x, y, z, r ≤ 1/2`, `4(x+y) ≤ 1`).  Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

theorem cell_core {Pi Q Prod R G v η t q σ x y z W Ec r : ℝ} (hG : 0 < G) (hv : 0 < v) (hη : 0 < η)
    (hσ : 0 < σ) (hPi : Pi = Q * (Prod * (1 + R)) / G) (hP : 0 < Prod) (hQ : Q = η ^ 2 * (t ^ 2 / q ^ 2))
    (ht : |t - σ| ≤ x * σ) (hq : |q - 1| ≤ y * 1) (hz : |v - σ| ≤ z * σ) (hx : x ≤ 1 / 2) (hy : y ≤ 1 / 2)
    (hz2 : z ≤ 1 / 2) (hxy : 4 * (x + y) ≤ 1) (hW : W = Q / σ ^ 2)
    (hProd : |Real.log Prod - 2 * Real.log (Real.sinh (π * Real.sqrt W) / (π * Real.sqrt W))| ≤ Ec)
    (hR : |R| ≤ r) (hr : r ≤ 1 / 2)
    (hΛ : 4 * (x + y + z) + 2 * π * (8 * (x + y) * η) + Ec + 2 * r ≤ 1) :
    |Pi - v ^ 2 * η ^ 2 * (Real.sinh (π * η) / (π * η)) ^ 2 / G| ≤
      2 * (4 * (x + y + z) + 2 * π * (8 * (x + y) * η) + Ec + 2 * r) *
        (v ^ 2 * η ^ 2 * (Real.sinh (π * η) / (π * η)) ^ 2 / G) := by
  have hpi := Real.pi_pos
  obtain ⟨hA1, hu⟩ := rho_alg hσ ht hq hz hx hy hz2
  have hu := hu hxy
  have hx0 : 0 ≤ x := by
    have := abs_nonneg (t - σ); nlinarith only [this, ht, hσ]
  have hy0 : 0 ≤ y := by
    have := abs_nonneg (q - 1); nlinarith only [this, hq]
  have htp : 0 < t := by
    have := (abs_le.mp ht).1
    nlinarith only [this, hσ, hx]
  have hqp : 0 < q := by
    have := (abs_le.mp hq).1
    nlinarith only [this, hy]
  have hQp : 0 < Q := by rw [hQ]; positivity
  have hWp : 0 < W := by rw [hW]; positivity
  have hQe : Q / (v ^ 2 * η ^ 2) = t ^ 2 / q ^ 2 / v ^ 2 := by
    rw [hQ]; field_simp
  have hWe : W = η ^ 2 * (t ^ 2 / q ^ 2 / σ ^ 2) := by rw [hW, hQ]; field_simp
  set u : ℝ := t ^ 2 / q ^ 2 / σ ^ 2 with hudef
  have hu0 : 0 ≤ u := by positivity
  have hsW : Real.sqrt W = η * Real.sqrt u := by
    rw [hWe, Real.sqrt_mul (by positivity), Real.sqrt_sq hη.le]
  have hsq : |Real.sqrt u - 1| ≤ |u - 1| := by
    have h1 : (Real.sqrt u - 1) * (Real.sqrt u + 1) = u - 1 := by
      have := Real.sq_sqrt hu0; nlinarith only [this]
    have h2 : 1 ≤ Real.sqrt u + 1 := by have := Real.sqrt_nonneg u; linarith only [this]
    rw [← h1, abs_mul, abs_of_pos (by linarith only [h2] : 0 < Real.sqrt u + 1)]
    nlinarith only [abs_nonneg (Real.sqrt u - 1), h2]
  have hδ : |Real.sqrt W - η| ≤ 8 * (x + y) * η := by
    rw [hsW]
    have : η * Real.sqrt u - η = η * (Real.sqrt u - 1) := by ring
    rw [this, abs_mul, abs_of_pos hη]
    calc η * |Real.sqrt u - 1| ≤ η * (8 * (x + y)) := mul_le_mul_of_nonneg_left (hsq.trans hu) hη.le
      _ = _ := by ring
  have hA1' : |Real.log (Q / (v ^ 2 * η ^ 2))| ≤ 4 * (x + y + z) := by rw [hQe]; exact hA1
  exact cell_ratio hG hv hη hQp hPi hP hWp hProd hA1' hδ hR hr hΛ

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.cell_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cell_core

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
