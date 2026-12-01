module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5LogS

/-!
# FIVE-U package E8, part 89: the cell algebra of clause (iii) (step C5.3 (3), pure real algebra)

* `cosh_sub_one_eq`: `(cosh(2π η) - 1)/(2π²) = η² (sinh(π η)/(π η))²` (`η > 0`), i.e. the main term of `E8Cl5` is
  `v² η² S(η)²/g` with `v = 1/Ai'(a_n)²`, `g = a_1 - a_n`, `S(x) = sinh(π x)/(π x)`;
* `abs_log_one_add_le`: `|log(1+R)| ≤ 2|R|` for `|R| ≤ 1/2`;
* `cell_ratio`: if `Π = Q · Prod · (1+R)/g` with `|log Prod - 2 log S(√W)| ≤ E_c`, `|log(Q/(v²η²))| ≤ A_1`, `|√W - η| ≤ δ`,
  `|R| ≤ r ≤ 1/2`, and `Λ = A_1 + 2πδ + E_c + 2r ≤ 1`, then `|Π - v²η²S(η)²/g| ≤ 2Λ · v²η²S(η)²/g`.

Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

lemma cosh_sub_one_eq {η : ℝ} (hη : 0 < η) :
    (Real.cosh (2 * π * η) - 1) / (2 * π ^ 2) = η ^ 2 * (Real.sinh (π * η) / (π * η)) ^ 2 := by
  have hpi := Real.pi_pos
  have h : Real.cosh (2 * π * η) = 1 + 2 * Real.sinh (π * η) ^ 2 := by
    rw [show 2 * π * η = 2 * (π * η) by ring, Real.cosh_two_mul, Real.cosh_sq]; ring
  rw [h]
  field_simp
  ring

lemma abs_log_one_add_le {R : ℝ} (hR : |R| ≤ 1 / 2) : |Real.log (1 + R)| ≤ 2 * |R| := by
  have h := abs_le.mp hR
  have hp : 0 < 1 + R := by linarith only [h.1]
  rw [abs_le]
  constructor
  · have h1 := Real.one_sub_inv_le_log_of_pos hp
    have h2 : 1 - (1 + R)⁻¹ = R / (1 + R) := by field_simp; ring
    rw [h2] at h1
    have h3 : -(2 * |R|) ≤ R / (1 + R) := by
      rw [le_div_iff₀ hp]
      rcases le_total 0 R with h0 | h0
      · rw [abs_of_nonneg h0]; nlinarith only [h0]
      · rw [abs_of_nonpos h0]; nlinarith only [h0, h.1]
    linarith only [h1, h3]
  · have := Real.log_le_sub_one_of_pos hp
    have h4 : R ≤ |R| := le_abs_self R
    have h5 := abs_nonneg R
    linarith only [this, h4, h5]

theorem cell_ratio {G v η Q W Prod R Pi Ec A1 δ r : ℝ} (hG : 0 < G) (hv : 0 < v) (hη : 0 < η) (hQ : 0 < Q)
    (hPi : Pi = Q * (Prod * (1 + R)) / G) (hP : 0 < Prod) (hW : 0 < W)
    (hProd : |Real.log Prod - 2 * Real.log (Real.sinh (π * Real.sqrt W) / (π * Real.sqrt W))| ≤ Ec)
    (hA1 : |Real.log (Q / (v ^ 2 * η ^ 2))| ≤ A1) (hδ : |Real.sqrt W - η| ≤ δ)
    (hR : |R| ≤ r) (hr : r ≤ 1 / 2) (hΛ : A1 + 2 * π * δ + Ec + 2 * r ≤ 1) :
    |Pi - v ^ 2 * η ^ 2 * (Real.sinh (π * η) / (π * η)) ^ 2 / G| ≤
      2 * (A1 + 2 * π * δ + Ec + 2 * r) * (v ^ 2 * η ^ 2 * (Real.sinh (π * η) / (π * η)) ^ 2 / G) := by
  have hpi := Real.pi_pos
  have hsW : 0 < Real.sqrt W := Real.sqrt_pos.mpr hW
  have hSη : 0 < Real.sinh (π * η) / (π * η) := div_pos (Real.sinh_pos_iff.mpr (by positivity)) (by positivity)
  set S : ℝ := Real.sinh (π * η) / (π * η) with hS
  set T : ℝ := v ^ 2 * η ^ 2 * S ^ 2 / G with hT
  have hT0 : 0 < T := by positivity
  have hR1 : |R| ≤ 1 / 2 := hR.trans hr
  have hRp : 0 < 1 + R := by have := (abs_le.mp hR1).1; linarith only [this]
  have hratio : Pi / T = Real.exp (Real.log (Q / (v ^ 2 * η ^ 2)) + Real.log Prod + Real.log (1 + R) -
      2 * Real.log S) := by
    rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log hP,
      Real.exp_log hRp, show (2 : ℝ) * Real.log S = Real.log (S ^ 2) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity), hPi, hT]
    field_simp
  have hl1 := hProd
  have hl2 := logS_lip hsW hη
  have hl3 := abs_log_one_add_le hR1
  have hsum : |Real.log (Q / (v ^ 2 * η ^ 2)) + Real.log Prod + Real.log (1 + R) - 2 * Real.log S| ≤
      A1 + 2 * π * δ + Ec + 2 * r := by
    have e : Real.log (Q / (v ^ 2 * η ^ 2)) + Real.log Prod + Real.log (1 + R) - 2 * Real.log S =
        Real.log (Q / (v ^ 2 * η ^ 2)) + (Real.log Prod - 2 * Real.log (Real.sinh (π * Real.sqrt W) / (π * Real.sqrt W))) +
        2 * (Real.log (Real.sinh (π * Real.sqrt W) / (π * Real.sqrt W)) - Real.log S) + Real.log (1 + R) := by ring
    rw [e]
    have hl2' : |Real.log (Real.sinh (π * Real.sqrt W) / (π * Real.sqrt W)) - Real.log S| ≤ π * δ :=
      hl2.trans (mul_le_mul_of_nonneg_left hδ hpi.le)
    have hl3' : |Real.log (1 + R)| ≤ 2 * r := hl3.trans (by linarith only [hR])
    have b1 := abs_le.mp hA1
    have b2 := abs_le.mp hl1
    have b3 := abs_le.mp hl2'
    have b4 := abs_le.mp hl3'
    rw [abs_le]
    constructor <;> linarith only [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]
  have hx1 : |Real.log (Q / (v ^ 2 * η ^ 2)) + Real.log Prod + Real.log (1 + R) - 2 * Real.log S| ≤ 1 :=
    hsum.trans hΛ
  have hE := Real.abs_exp_sub_one_le hx1
  rw [← hratio] at hE
  have e2 : Pi - T = (Pi / T - 1) * T := by field_simp
  rw [e2, abs_mul, abs_of_pos hT0]
  have hΛ0 : 0 ≤ A1 + 2 * π * δ + Ec + 2 * r := (abs_nonneg _).trans hsum
  refine mul_le_mul_of_nonneg_right (hE.trans ?_) hT0.le
  have := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2)
  linarith only [this]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.cell_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cell_ratio

/-- `|log(1+e)| ≤ 2|e|` for the relative errors `u = 1 + e`: the logarithm of a ratio `a/b` with `|a - b| ≤ x b`, `x ≤ 1/2`. -/
lemma abs_log_ratio_le {a b x : ℝ} (hb : 0 < b) (h : |a - b| ≤ x * b) (hx : x ≤ 1 / 2) :
    0 < a ∧ |Real.log (a / b)| ≤ 2 * x := by
  have hx0 : 0 ≤ x := by
    have := (abs_nonneg _).trans h
    by_contra hneg
    push Not at hneg
    nlinarith only [this, hneg, hb]
  have e : a / b = 1 + (a - b) / b := by field_simp; ring
  have h1 : |(a - b) / b| ≤ x := by
    rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]; exact h
  have hp : 0 < 1 + (a - b) / b := by have := (abs_le.mp h1).1; linarith only [this, hx]
  refine ⟨?_, ?_⟩
  · have : 0 < a / b := by rw [e]; exact hp
    exact (div_pos_iff_of_pos_right hb).mp this
  · rw [e]
    exact (abs_log_one_add_le (h1.trans hx)).trans (by linarith only [h1])

/-- The cell weight ratio: `ρ = t²/q²` (`t = t'(n)`, `q = χ̃'/(χ^sh)'`), `σ = κ s'(n)`, `v = 1/Ai'(a_n)²`. -/
theorem rho_alg {t v σ q x y z : ℝ} (hσ : 0 < σ) (hx : |t - σ| ≤ x * σ) (hy : |q - 1| ≤ y * 1)
    (hz : |v - σ| ≤ z * σ) (hx2 : x ≤ 1 / 2) (hy2 : y ≤ 1 / 2) (hz2 : z ≤ 1 / 2) :
    |Real.log (t ^ 2 / q ^ 2 / v ^ 2)| ≤ 4 * (x + y + z) ∧
      (4 * (x + y) ≤ 1 → |t ^ 2 / q ^ 2 / σ ^ 2 - 1| ≤ 8 * (x + y)) := by
  obtain ⟨ht0, hlt⟩ := abs_log_ratio_le hσ hx hx2
  obtain ⟨hq0, hlq⟩ := abs_log_ratio_le (one_pos) hy hy2
  obtain ⟨hv0, hlv⟩ := abs_log_ratio_le hσ hz hz2
  have e1 : Real.log (t ^ 2 / q ^ 2 / v ^ 2) =
      2 * Real.log (t / σ) - 2 * Real.log (q / 1) - 2 * Real.log (v / σ) := by
    rw [div_one, Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_div ht0.ne' hσ.ne', Real.log_div hv0.ne' hσ.ne']
    push_cast; ring
  have e2 : Real.log (t ^ 2 / q ^ 2 / σ ^ 2) = 2 * Real.log (t / σ) - 2 * Real.log (q / 1) := by
    rw [div_one, Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_div ht0.ne' hσ.ne']
    push_cast; ring
  have a1 := abs_le.mp hlt
  have a2 := abs_le.mp hlq
  have a3 := abs_le.mp hlv
  refine ⟨?_, fun h4 => ?_⟩
  · rw [e1, abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  · have hb : |2 * Real.log (t / σ) - 2 * Real.log (q / 1)| ≤ 4 * (x + y) := by
      rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2]
    have hb' : |Real.log (t ^ 2 / q ^ 2 / σ ^ 2)| ≤ 4 * (x + y) := by rw [e2]; exact hb
    have hex := Real.abs_exp_sub_one_le (hb'.trans h4)
    rw [Real.exp_log (by positivity)] at hex
    linarith only [hex, hb']

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.rho_alg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rho_alg

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
