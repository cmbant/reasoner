module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpEtildeGt

/-!
# The pointwise `Ẽ` clauses of `E4`, with the `k`-mismatch of `B_1` absorbed (`cts:regI-vdC`)

`etilde_clause_gt_of_line` and `etilde_clause_lobe_of_line` take `B_1 = Re secB1(ampB^{k_x})` exactly (`k_x = 4π c x/3`, the Hankel
parameter).  The `B_1` of `E4` is a `C¹` function built with `k = c`, so it equals `Re secB1(ampB^{k_x})` only up to `O(1/c)`.
`etilde_E4_point` takes `|B_1 - Re secB1(ampB^{k_x})| ≤ C₁/c` and returns both clauses of `E4` for the actual `B_1`: the difference of the two
`Ẽ` is `4π√(2π/(3x)) (B_1 - B_1^{(k_x)}) Ai(-v) Ai'(-v) 1_{v ≥ 1}`, and `|Ai Ai'| ≤ 15` on `v ≥ 1`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign FormalResearch.Special

noncomputable section

/-- `|Ai(-v) Ai'(-v)| ≤ 15` for `v ≥ 0`. -/
lemma abs_airy_prod_le {v : ℝ} (hv : 0 ≤ v) : |airyAi (-v) * airyAi' (-v)| ≤ 15 := by
  have h1 := abs_airyAi_le_of_nonpos (x := -v) (by linarith only [hv])
  have h2 := abs_airyAi'_le_of_nonpos (x := -v) (by linarith only [hv])
  rw [abs_neg, abs_of_nonneg hv] at h1 h2
  have hp : 0 < (1 + v) := by linarith only [hv]
  have e : (1 + v) ^ (-(1 / 4) : ℝ) * (1 + v) ^ (1 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add hp]; norm_num
  rw [abs_mul]
  calc |airyAi (-v)| * |airyAi' (-v)| ≤ (3 * (1 + v) ^ (-(1 / 4) : ℝ)) * (5 * (1 + v) ^ (1 / 4 : ℝ)) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = 15 * ((1 + v) ^ (-(1 / 4) : ℝ) * (1 + v) ^ (1 / 4 : ℝ)) := by ring
    _ = 15 := by rw [e]; ring

lemma inv_le_rpow_two_thirds' {c : ℝ} (hc : 1 ≤ c) : c⁻¹ ≤ c ^ (-(2 / 3) : ℝ) := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hc (by norm_num)

/-- **Both `Ẽ` clauses of `E4`, pointwise, for the actual `B_1`.**  Class: proved (`etilde_clause_gt_of_line`, `etilde_clause_lobe_of_line`,
and `|Ai Ai'| ≤ 15` for the `B_1` mismatch). -/
theorem etilde_E4_point (C₁ Cx : ℝ) (hC₁ : 1 ≤ C₁) (hCx : 0 ≤ Cx) {CK CV CS CR CE c₀ s₁ x₀ : ℝ} (hs₁ : 0 < s₁)
    (hs₁1 : s₁ ≤ 1) (hx₀ : 0 < x₀) (hCK : 0 ≤ CK) (hCV : 0 ≤ CV) (hCS : 0 ≤ CS) (hCR : 0 ≤ CR) (hCE : 0 ≤ CE)
    (hc₀ : 0 < c₀) :
    ∃ K Cg : ℝ, 0 ≤ K ∧ 2 ≤ Cg ∧
    ∀ {δ k c a ψ rs x Cpre Csub B1 B1k : ℝ} {F ψt : ℂ → ℂ} {E : ℂ} {Hval : ℝ} (v τ : ℝ),
      Real.exp 1 ≤ c → x₀ ≤ x → -(s₁ ^ 2 / 2) ≤ a → 0 ≤ sigmaDelta δ a → 0 ≤ δ →
      (Hval : ℂ) = (Real.sqrt (2 * c / (3 * x)) : ℝ) * Complex.exp ((π : ℂ) * Complex.I / 4) *
        edgePieces δ k c a s₁ F →
      edgePieces δ k c a s₁ F = modelInt δ k c a ψ s₁ rs F ψt + remInt δ k c a ψ s₁ rs F ψt + E →
      B1k = (secB1 (ampBa δ k F ψt a) (ahat a ψ c)).re →
      v = -(c ^ (2 / 3 : ℝ) * (a + ψ / c)) / 2 ^ (2 / 3 : ℝ) → τ = c ^ (1 / 3 : ℝ) * sigmaDelta δ a →
      0 < τ → τ < 1 →
      |2 * Real.sqrt (2 / (3 * x)) * (secC0 (ampBa δ k F ψt a) (ahat a ψ c)).re - Cpre| ≤ C₁ * c⁻¹ →
      |-2 * Real.sqrt (2 * π / (3 * x)) * (secC1 (ampBa δ k F ψt a) rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re - Csub| ≤
        C₁ * (δ + c⁻¹) →
      δ ≤ C₁ * c⁻¹ * Real.log c → |B1 - B1k| ≤ C₁ * c⁻¹ → |B1| ≤ C₁ * c ^ (-(2 / 3) : ℝ) →
      2 * Real.sqrt (2 * π / (3 * x)) ≤ Cx → a + ψ / c ≤ s₁ ^ 2 / 2 →
      (∀ h : ℝ, 0 < h → h ≤ s₁ / 2 → ‖remInt δ k c a ψ s₁ rs F ψt‖ ≤ remLineRHS CK s₁ c (a + ψ / c) h) →
      (∀ s₀ : ℝ, 0 < s₀ → a + ψ / c = -(s₀ ^ 2) → 2 ≤ c * s₀ ^ 3 →
        ‖remInt δ k c a ψ s₁ rs F ψt‖ ≤ saddleRHS CV CS s₁ c s₀) →
      ‖E‖ ≤ CR / c ^ 2 + CE * Real.exp (-(c * c₀)) →
      (-1 < v →
        |Hval - Cpre * c ^ (1 / 3 : ℝ) * Ihalf (-v) τ - Csub * c ^ (-(1 / 3) : ℝ) * J32 v τ -
            4 * π * Real.sqrt (2 * π / (3 * x)) * B1 * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0)| ≤
          K * (c ^ (-(2 / 3) : ℝ) * (1 + max v 0) ^ (-(1 / 2) : ℝ) + c⁻¹ +
            c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + max v 0) ^ (1 / 2 : ℝ) *
              Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0)))) ∧
      (v ≤ -1 →
        |Hval - Cpre * c ^ (1 / 3 : ℝ) * Ihalf (-v) τ - Csub * c ^ (-(1 / 3) : ℝ) * J32 v τ -
            4 * π * Real.sqrt (2 * π / (3 * x)) * B1 * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0)| ≤
          K * (c ^ (-(2 / 3) : ℝ) * Real.exp (-(|v| ^ (3 / 2 : ℝ) / Cg)) + c ^ (-(3 / 2) : ℝ))) := by
  have hC₁' : 1 ≤ 2 * C₁ := by linarith only [hC₁]
  obtain ⟨Kg, hKg, Hg⟩ := etilde_clause_gt_of_line (2 * C₁) Cx hC₁' hCx hs₁ hs₁1 hx₀ hCK hCV hCS hCR hCE hc₀
  obtain ⟨Kl, Cg, hKl, hCg, Hl⟩ := etilde_clause_lobe_of_line (2 * C₁) Cx hC₁' hCx hs₁ hs₁1 hx₀ hCK hCR hCE hc₀
  refine ⟨max Kg Kl + 30 * π * Cx * C₁, Cg, by positivity, hCg, ?_⟩
  intro δ k c a ψ rs x Cpre Csub B1 B1k F ψt E Hval v τ hc hx hah hσ hδ0 hHank hS5 hB1k hv hτ hτ0 hτ1 hP hS hδ hBd hB hOx
    hahs hline hsad hEb
  have hc0 : 0 < c := lt_of_lt_of_le (Real.exp_pos 1) hc
  have hc1 : 1 ≤ c := ((Real.add_one_le_exp 1).trans hc).trans' (by norm_num)
  have hci : 0 ≤ c⁻¹ := by positivity
  have hq : 0 ≤ c ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
  have hpi : 0 < π := Real.pi_pos
  have hC₁0 : 0 ≤ C₁ := by linarith only [hC₁]
  have h2C : C₁ ≤ 2 * C₁ := by linarith only [hC₁]
  have hP' := hP.trans (mul_le_mul_of_nonneg_right h2C hci)
  have hS' := hS.trans (mul_le_mul_of_nonneg_right h2C (by positivity : 0 ≤ δ + c⁻¹))
  have hδ' := hδ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2C hci) (Real.log_nonneg hc1))
  have hBk : |B1k| ≤ 2 * C₁ * c ^ (-(2 / 3) : ℝ) := by
    have h1 : |B1k| ≤ |B1| + |B1 - B1k| := by
      have := abs_sub_abs_le_abs_sub B1 (B1 - B1k)
      have e : B1 - (B1 - B1k) = B1k := by ring
      rw [e] at this
      have h2 := abs_sub_comm B1 (B1 - B1k)
      have h3 := abs_sub_abs_le_abs_sub B1k B1
      linarith only [abs_sub_comm B1k B1, h3, abs_nonneg B1]
    have h2 : C₁ * c⁻¹ ≤ C₁ * c ^ (-(2 / 3) : ℝ) := mul_le_mul_of_nonneg_left (inv_le_rpow_two_thirds' hc1) (by linarith only [hC₁])
    linarith only [h1, hB, hBd, h2]
  have hm0 : 0 ≤ max v 0 := le_max_right _ _
  have hL0 : 0 ≤ Real.log c := Real.log_nonneg hc1
  have hW1 : 0 ≤ c ^ (-(2 / 3) : ℝ) * (1 + max v 0) ^ (-(1 / 2) : ℝ) :=
    mul_nonneg hq (Real.rpow_nonneg (by linarith only [hm0]) _)
  have hW3 : 0 ≤ c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + max v 0) ^ (1 / 2 : ℝ) *
      Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hc0.le _) hL0)
      (Real.rpow_nonneg (by linarith only [hm0]) _)) (Real.exp_pos _).le
  refine ⟨fun hv1 => ?_, fun hv1 => ?_⟩
  · have H := Hg (δ := δ) (k := k) (c := c) (a := a) (ψ := ψ) (rs := rs) (x := x) (Cpre := Cpre) (Csub := Csub) (B1 := B1k)
      (F := F) (ψt := ψt) (E := E) (Hval := Hval) v τ hc hx hah hσ hδ0 hHank hS5 hB1k hv hτ hτ0 hτ1 hv1 hP' hS' hδ' hBk hOx
      hline hsad hEb
    set W : ℝ := c ^ (-(2 / 3) : ℝ) * (1 + max v 0) ^ (-(1 / 2) : ℝ) + c⁻¹ +
      c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + max v 0) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0)) with hW
    have hWc : c⁻¹ ≤ W := by rw [hW]; linarith only [hW1, hW3]
    have hW0 : 0 ≤ W := hci.trans hWc
    set X : ℝ := 4 * π * Real.sqrt (2 * π / (3 * x)) with hX
    have hX0 : 0 ≤ X := by positivity
    have hXle : X ≤ 2 * π * Cx := by
      rw [hX]; nlinarith only [hOx, hpi]
    have e : Hval - Cpre * c ^ (1 / 3 : ℝ) * Ihalf (-v) τ - Csub * c ^ (-(1 / 3) : ℝ) * J32 v τ -
        4 * π * Real.sqrt (2 * π / (3 * x)) * B1 * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0) =
        (Hval - Cpre * c ^ (1 / 3 : ℝ) * Ihalf (-v) τ - Csub * c ^ (-(1 / 3) : ℝ) * J32 v τ -
          4 * π * Real.sqrt (2 * π / (3 * x)) * B1k * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0)) +
        X * (B1k - B1) * (airyAi (-v) * airyAi' (-v)) * (if 1 ≤ v then 1 else 0) := by
      rw [hX]; ring
    have hd : |X * (B1k - B1) * (airyAi (-v) * airyAi' (-v)) * (if 1 ≤ v then 1 else 0)| ≤
        2 * π * Cx * (C₁ * c⁻¹) * 15 := by
      by_cases h1v : 1 ≤ v
      · simp only [h1v, ↓reduceIte, mul_one]
        have hA := abs_airy_prod_le (v := v) (by linarith only [h1v])
        rw [abs_mul, abs_mul, abs_of_nonneg hX0, abs_sub_comm]
        have h1 : X * |B1 - B1k| ≤ 2 * π * Cx * (C₁ * c⁻¹) :=
          mul_le_mul hXle hBd (abs_nonneg _) (by positivity)
        exact mul_le_mul h1 hA (abs_nonneg _) (by positivity)
      · simp only [h1v, ↓reduceIte, mul_zero, abs_zero]
        positivity
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have hKm : Kg ≤ max Kg Kl := le_max_left _ _
    have h1 : |Hval - Cpre * c ^ (1 / 3 : ℝ) * Ihalf (-v) τ - Csub * c ^ (-(1 / 3) : ℝ) * J32 v τ -
          4 * π * Real.sqrt (2 * π / (3 * x)) * B1k * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0)| ≤
        max Kg Kl * W := H.trans (mul_le_mul_of_nonneg_right hKm hW0)
    have h2 : 2 * π * Cx * (C₁ * c⁻¹) * 15 ≤ 30 * π * Cx * C₁ * W := by
      have : 2 * π * Cx * (C₁ * c⁻¹) * 15 = 30 * π * Cx * C₁ * c⁻¹ := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hWc (by positivity)
    nlinarith only [h1, hd, h2]
  · have H := Hl (δ := δ) (k := k) (c := c) (a := a) (ψ := ψ) (rs := rs) (x := x) (Cpre := Cpre) (Csub := Csub) (B1 := B1k)
      (F := F) (ψt := ψt) (E := E) (Hval := Hval) v τ hc hx hah hσ hδ0 hHank hS5 hB1k hv hτ hτ0 hτ1 hv1 hP' hS' hδ' hBk hOx
      hahs hline hEb
    have hv1' : ¬ (1 ≤ v) := by intro h; linarith only [h, hv1]
    have e : 4 * π * Real.sqrt (2 * π / (3 * x)) * B1 * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0) = 0 := by
      simp [hv1']
    have e' : 4 * π * Real.sqrt (2 * π / (3 * x)) * B1k * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0) = 0 := by
      simp [hv1']
    rw [e]
    rw [e'] at H
    refine H.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · have : 0 ≤ 30 * π * Cx * C₁ := by positivity
      linarith only [le_max_right Kg Kl, this]
    · positivity

end

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.etilde_E4_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms etilde_E4_point

end FormalResearch.ModularBootstrap.FiveTerm
