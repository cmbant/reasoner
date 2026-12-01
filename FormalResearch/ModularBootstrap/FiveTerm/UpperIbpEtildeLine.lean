module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpRemClause

/-!
# The `Ẽ` clauses of `E4` with the remainder bound discharged (`cts:regI-vdC`)

**Proved.**  `etilde_clause_lobe_of_line` (`v ≤ -1`) and `etilde_clause_mid_of_line` (`-1 < v ≤ 2`) are `etilde_clause_lobe` and `etilde_clause_gt`
with the S7 hypothesis `hRem` replaced by its inputs: the line bound of `upperIbp_s5` for `remInt` (`remLineRHS`) and the S5 error bound for `E`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign FormalResearch.Special

noncomputable section

/-- **The lobe clause (`v ≤ -1`) with `hRem` discharged.**  Class: proved. -/
theorem etilde_clause_lobe_of_line (C₁ Cx : ℝ) (hC₁ : 1 ≤ C₁) (hCx : 0 ≤ Cx) {CK CR CE c₀ s₁ x₀ : ℝ} (hs₁ : 0 < s₁)
    (hs₁1 : s₁ ≤ 1) (hx₀ : 0 < x₀) (hCK : 0 ≤ CK) (hCR : 0 ≤ CR) (hCE : 0 ≤ CE) (hc₀ : 0 < c₀) :
    ∃ K Cg' : ℝ, 0 ≤ K ∧ 2 ≤ Cg' ∧
    ∀ {δ k c a ψ rs x Cpre Csub B1 : ℝ} {F ψt : ℂ → ℂ} {E : ℂ} {Hval : ℝ} (v τ : ℝ),
      Real.exp 1 ≤ c → x₀ ≤ x → -(s₁ ^ 2 / 2) ≤ a → 0 ≤ sigmaDelta δ a → 0 ≤ δ →
      (Hval : ℂ) = (Real.sqrt (2 * c / (3 * x)) : ℝ) * Complex.exp ((π : ℂ) * Complex.I / 4) *
        edgePieces δ k c a s₁ F →
      edgePieces δ k c a s₁ F = modelInt δ k c a ψ s₁ rs F ψt + remInt δ k c a ψ s₁ rs F ψt + E →
      B1 = (secB1 (ampBa δ k F ψt a) (ahat a ψ c)).re →
      v = -(c ^ (2 / 3 : ℝ) * (a + ψ / c)) / 2 ^ (2 / 3 : ℝ) → τ = c ^ (1 / 3 : ℝ) * sigmaDelta δ a →
      0 < τ → τ < 1 → v ≤ -1 →
      |2 * Real.sqrt (2 / (3 * x)) * (secC0 (ampBa δ k F ψt a) (ahat a ψ c)).re - Cpre| ≤ C₁ * c⁻¹ →
      |-2 * Real.sqrt (2 * π / (3 * x)) * (secC1 (ampBa δ k F ψt a) rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re - Csub| ≤
        C₁ * (δ + c⁻¹) →
      δ ≤ C₁ * c⁻¹ * Real.log c → |B1| ≤ C₁ * c ^ (-(2 / 3) : ℝ) →
      2 * Real.sqrt (2 * π / (3 * x)) ≤ Cx →
      a + ψ / c ≤ s₁ ^ 2 / 2 →
      (∀ h : ℝ, 0 < h → h ≤ s₁ / 2 → ‖remInt δ k c a ψ s₁ rs F ψt‖ ≤ remLineRHS CK s₁ c (a + ψ / c) h) →
      ‖E‖ ≤ CR / c ^ 2 + CE * Real.exp (-(c * c₀)) →
      |Hval - Cpre * c ^ (1 / 3 : ℝ) * Ihalf (-v) τ - Csub * c ^ (-(1 / 3) : ℝ) * J32 v τ -
          4 * π * Real.sqrt (2 * π / (3 * x)) * B1 * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0)| ≤
        K * (c ^ (-(2 / 3) : ℝ) * Real.exp (-(|v| ^ (3 / 2 : ℝ) / Cg')) + c ^ (-(3 / 2) : ℝ)) := by
  obtain ⟨C, hC0, hR⟩ := hRem_lobe (CK := CK) (CR := CR) (CE := CE) (c₀ := c₀) (x₀ := x₀) hs₁ hs₁1 hx₀ hCK hCR hCE hc₀
  set C₁' : ℝ := max C₁ C with hC₁'
  have hC₁'1 : 1 ≤ C₁' := le_max_of_le_left hC₁
  have hle : C₁ ≤ C₁' := le_max_left _ _
  have hleC : C ≤ C₁' := le_max_right _ _
  obtain ⟨K, Cg', hK, hCg', H⟩ := etilde_clause_lobe C₁' Cx 2 hC₁'1 hCx (by norm_num)
  refine ⟨K, Cg', hK, hCg', ?_⟩
  intro δ k c a ψ rs x Cpre Csub B1 F ψt E Hval v τ hc hx hah hσ hδ0 hHank hS5 hB1 hv hτ hτ0 hτ1 hv1 hP hS hδ hB hOx
    hahs hline hEb
  have hc0 : 0 < c := lt_of_lt_of_le (Real.exp_pos 1) hc
  have hx0 : 0 < x := lt_of_lt_of_le hx₀ hx
  have hci : 0 ≤ c⁻¹ := by positivity
  have hq : 0 ≤ c ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
  refine H v τ hc hx0 hs₁ hah hσ hδ0 hHank hS5 hB1 hv hτ hτ0 hτ1 hv1
    (hP.trans (mul_le_mul_of_nonneg_right hle hci))
    (hS.trans (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ δ + c⁻¹)))
    (hδ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hci)
      (Real.log_nonneg (((Real.add_one_le_exp 1).trans hc).trans' (by norm_num)))))
    (hB.trans (mul_le_mul_of_nonneg_right hle hq)) hOx ?_
  have h1 := hR hc hx hv hv1 hahs hline hEb
  refine h1.trans (mul_le_mul_of_nonneg_right hleC (by positivity))

/-- **The `v > -1` clause with `hRem` discharged for `v ≤ 2`.**  Class: proved.  (The range `v > 2` needs the saddle contour and is not
covered: see `etilde_clause_gt`.) -/
theorem etilde_clause_mid_of_line (C₁ Cx : ℝ) (hC₁ : 1 ≤ C₁) (hCx : 0 ≤ Cx) {CK CR CE c₀ s₁ x₀ : ℝ} (hs₁ : 0 < s₁)
    (hs₁1 : s₁ ≤ 1) (hx₀ : 0 < x₀) (hCK : 0 ≤ CK) (hCR : 0 ≤ CR) (hCE : 0 ≤ CE) (hc₀ : 0 < c₀) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {δ k c a ψ rs x Cpre Csub B1 : ℝ} {F ψt : ℂ → ℂ} {E : ℂ} {Hval : ℝ} (v τ : ℝ),
      Real.exp 1 ≤ c → x₀ ≤ x → -(s₁ ^ 2 / 2) ≤ a → 0 ≤ sigmaDelta δ a → 0 ≤ δ →
      (Hval : ℂ) = (Real.sqrt (2 * c / (3 * x)) : ℝ) * Complex.exp ((π : ℂ) * Complex.I / 4) *
        edgePieces δ k c a s₁ F →
      edgePieces δ k c a s₁ F = modelInt δ k c a ψ s₁ rs F ψt + remInt δ k c a ψ s₁ rs F ψt + E →
      B1 = (secB1 (ampBa δ k F ψt a) (ahat a ψ c)).re →
      v = -(c ^ (2 / 3 : ℝ) * (a + ψ / c)) / 2 ^ (2 / 3 : ℝ) → τ = c ^ (1 / 3 : ℝ) * sigmaDelta δ a →
      0 < τ → τ < 1 → -1 < v → v ≤ 2 →
      |2 * Real.sqrt (2 / (3 * x)) * (secC0 (ampBa δ k F ψt a) (ahat a ψ c)).re - Cpre| ≤ C₁ * c⁻¹ →
      |-2 * Real.sqrt (2 * π / (3 * x)) * (secC1 (ampBa δ k F ψt a) rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re - Csub| ≤
        C₁ * (δ + c⁻¹) →
      δ ≤ C₁ * c⁻¹ * Real.log c → |B1| ≤ C₁ * c ^ (-(2 / 3) : ℝ) →
      2 * Real.sqrt (2 * π / (3 * x)) ≤ Cx →
      (∀ h : ℝ, 0 < h → h ≤ s₁ / 2 → ‖remInt δ k c a ψ s₁ rs F ψt‖ ≤ remLineRHS CK s₁ c (a + ψ / c) h) →
      ‖E‖ ≤ CR / c ^ 2 + CE * Real.exp (-(c * c₀)) →
      |Hval - Cpre * c ^ (1 / 3 : ℝ) * Ihalf (-v) τ - Csub * c ^ (-(1 / 3) : ℝ) * J32 v τ -
          4 * π * Real.sqrt (2 * π / (3 * x)) * B1 * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0)| ≤
        K * (c ^ (-(2 / 3) : ℝ) * (1 + max v 0) ^ (-(1 / 2) : ℝ) + c⁻¹ +
          c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + max v 0) ^ (1 / 2 : ℝ) *
            Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0))) := by
  obtain ⟨C, hC0, hR⟩ := hRem_mid (CK := CK) (CR := CR) (CE := CE) (c₀ := c₀) (x₀ := x₀) hs₁ hs₁1 hx₀ hCK hCR hCE hc₀
  set C₁' : ℝ := max C₁ C with hC₁'
  have hC₁'1 : 1 ≤ C₁' := le_max_of_le_left hC₁
  have hle : C₁ ≤ C₁' := le_max_left _ _
  have hleC : C ≤ C₁' := le_max_right _ _
  obtain ⟨K, hK, H⟩ := etilde_clause_gt C₁' Cx hC₁'1 hCx
  refine ⟨K, hK, ?_⟩
  intro δ k c a ψ rs x Cpre Csub B1 F ψt E Hval v τ hc hx hah hσ hδ0 hHank hS5 hB1 hv hτ hτ0 hτ1 hv1 hv2 hP hS hδ hB hOx
    hline hEb
  have hc0 : 0 < c := lt_of_lt_of_le (Real.exp_pos 1) hc
  have hx0 : 0 < x := lt_of_lt_of_le hx₀ hx
  have hc1 : 1 ≤ c := ((Real.add_one_le_exp 1).trans hc).trans' (by norm_num)
  have hci : 0 ≤ c⁻¹ := by positivity
  have hq : 0 ≤ c ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
  refine H v τ hc hx0 hs₁ hah hσ hδ0 hHank hS5 hB1 hv hτ hτ0 hτ1 hv1
    (hP.trans (mul_le_mul_of_nonneg_right hle hci))
    (hS.trans (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ δ + c⁻¹)))
    (hδ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hci) (Real.log_nonneg hc1)))
    (hB.trans (mul_le_mul_of_nonneg_right hle hq)) hOx ?_
  have h1 := hR hc hx hv hv2 hline hEb
  have hm0 : 0 ≤ max v 0 := le_max_right _ _
  have hW : 0 ≤ (1 + max v 0) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith only [hm0]) _
  have h3 : 0 ≤ c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + max v 0) ^ (1 / 2 : ℝ) *
      Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hc0.le _) (Real.log_nonneg hc1))
      (Real.rpow_nonneg (by linarith only [hm0]) _)) (Real.exp_pos _).le
  refine h1.trans (mul_le_mul hleC ?_ (by positivity) (by linarith only [hC₁'1]))
  linarith only [h3]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.etilde_clause_lobe_of_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms etilde_clause_lobe_of_line

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.etilde_clause_mid_of_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms etilde_clause_mid_of_line

end

end FormalResearch.ModularBootstrap.FiveTerm
