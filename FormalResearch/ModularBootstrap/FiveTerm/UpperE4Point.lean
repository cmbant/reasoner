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

/-- Generic Region-I decomposition for an arbitrary amplitude `B : ℂ → ℂ` and pieces `Ep = Mint + Rm + E`. -/
theorem upperIbp_regI_decomp_gen {B : ℂ → ℂ} {δ c a ψ s₁ rs x : ℝ} {Ep Rm E : ℂ} {Hval : ℝ}
    (hc : 0 < c) (hx : 0 < x) (hs : 0 < s₁) (hah : -(s₁ ^ 2 / 2) ≤ a) (hσ : 0 ≤ sigmaDelta δ a)
    (hHank : (Hval : ℂ) = (Real.sqrt (2 * c / (3 * x)) : ℝ) * Complex.exp ((π : ℂ) * Complex.I / 4) * Ep)
    (hS5 : Ep = (∫ u : ℝ, modelAmp (sigmaDelta δ a) ψ (ahat a ψ c)
        (secC0 B (ahat a ψ c)) (secC1 B rs (ahat a ψ c) (sigmaDelta δ a : ℂ)) (secB1 B (ahat a ψ c))
        ((u : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase c a s₁ u) + Rm + E) :
    ∃ R : ℝ,
      Hval = (2 * Real.sqrt (2 / (3 * x)) * (secC0 B (ahat a ψ c)).re) * c ^ (1 / 3 : ℝ) *
          Ihalf (-(-(c ^ (2 / 3 : ℝ) * (a + ψ / c)) / 2 ^ (2 / 3 : ℝ))) (c ^ (1 / 3 : ℝ) * sigmaDelta δ a) +
        (-2 * Real.sqrt (2 * π / (3 * x)) *
            (secC1 B rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re) * c ^ (-(1 / 3) : ℝ) *
          J32 (-(c ^ (2 / 3 : ℝ) * (a + ψ / c)) / 2 ^ (2 / 3 : ℝ)) (c ^ (1 / 3 : ℝ) * sigmaDelta δ a) +
        (2 * Real.sqrt (2 * π / (3 * x)) * (secB1 B (ahat a ψ c)).re) *
          K1ker (-(c ^ (2 / 3 : ℝ) * (a + ψ / c)) / 2 ^ (2 / 3 : ℝ)) (c ^ (1 / 3 : ℝ) * sigmaDelta δ a) + R ∧
      |R| ≤ Real.sqrt (2 * c / (3 * x)) * (‖Rm‖ + ‖E‖) := by
  set σ : ℝ := sigmaDelta δ a with hσdef
  set μ : ℝ := c ^ (-(1 / 3 : ℝ)) with hμdef
  have hμ : 0 < μ := Real.rpow_pos_of_pos hc _
  have hμ3 : c * μ ^ 3 = 1 := by
    have : μ ^ 3 = c ^ (-1 : ℝ) := by rw [hμdef, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
    rw [this, Real.rpow_neg_one]; field_simp
  have hcμ : c * μ = c ^ (2 / 3 : ℝ) := by rw [hμdef, ← Real.rpow_one_add' hc.le (by norm_num)]; norm_num
  have hμinv : σ / μ = c ^ (1 / 3 : ℝ) * σ := by rw [hμdef, Real.rpow_neg hc.le, div_inv_eq_mul, mul_comm]
  set ahr : ℝ := a + ψ / c with hahr
  have hlin : c * ahr = c * a + ψ := by rw [hahr]; field_simp
  have hahat : ahat a ψ c = (ahr : ℂ) := by unfold ahat; rw [hahr]; push_cast; rfl
  set v : ℝ := -(c ^ (2 / 3 : ℝ) * ahr) / 2 ^ (2 / 3 : ℝ) with hv
  have h23 : (0 : ℝ) < 2 ^ (2 / 3 : ℝ) := by positivity
  have hahv : c * μ * ahr = -(2 ^ (2 / 3 : ℝ) * v) := by rw [hcμ, hv]; field_simp
  have hahu : c * μ * ahr = 2 ^ (2 / 3 : ℝ) * (-v) := by rw [hahv]; ring
  have hd0 : 0 < s₁ / 2 := by positivity
  have hmod : (∫ u : ℝ, modelAmp σ ψ (ahat a ψ c) (secC0 B (ahat a ψ c))
        (secC1 B rs (ahat a ψ c) (σ : ℂ)) (secB1 B (ahat a ψ c))
        ((u : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase c a s₁ u) =
      secC0 B (ahat a ψ c) * lineT (fun _ => 1) c (ahr : ℂ) σ (s₁ / 2) +
      secC1 B rs (ahat a ψ c) (σ : ℂ) * lineT (fun s => s ^ 2 + (ahr : ℂ)) c (ahr : ℂ) σ (s₁ / 2) +
      secB1 B (ahat a ψ c) * lineT (fun s => Complex.I * s) c (ahr : ℂ) σ (s₁ / 2) := by
    rw [hahat]; exact modelInt_split hc hs hah hσ hlin _ _ _
  have T0 := lineT0_eq (u := -v) hμ hμ3 hσ hd0 hahu
  have T1 := lineT1_eq hμ hμ3 hσ hd0 hahv
  have T2 := lineT2_eq hμ hμ3 hσ hd0 hahv
  set sq : ℝ := Real.sqrt (2 * c / (3 * x)) with hsq
  set eI : ℂ := Complex.exp ((π : ℂ) * Complex.I / 4) with heI
  set C0 := secC0 B (ahat a ψ c) with hC0
  set C1 := secC1 B rs (ahat a ψ c) (σ : ℂ) with hC1
  set B1 := secB1 B (ahat a ψ c) with hB1
  have hmain : (Hval : ℂ) = (sq : ℂ) * (C0 * ((μ ^ (1 / 2 : ℝ) * (2 * Ihalf (-v) (σ / μ)) : ℝ) : ℂ) +
      C1 * ((μ ^ (5 / 2 : ℝ) * (-2 * Real.sqrt π * J32 v (σ / μ)) : ℝ) : ℂ) +
      B1 * ((μ ^ (3 / 2 : ℝ) * (2 * Real.sqrt π * K1ker v (σ / μ)) : ℝ) : ℂ)) + (sq : ℂ) * (eI * (Rm + E)) := by
    rw [hHank, hS5, hmod, ← T0, ← T1, ← T2]; ring
  obtain ⟨hs0, hs1, hs2⟩ := regI_scalings hc hx
  refine ⟨((sq : ℂ) * (eI * (Rm + E))).re, ?_, ?_⟩
  · have hre := congrArg Complex.re hmain
    simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    rw [hμinv] at hre
    have e0 : sq * (C0.re * (μ ^ (1 / 2 : ℝ) * (2 * Ihalf (-v) (c ^ (1 / 3 : ℝ) * σ)))) =
        2 * Real.sqrt (2 / (3 * x)) * C0.re * c ^ (1 / 3 : ℝ) * Ihalf (-v) (c ^ (1 / 3 : ℝ) * σ) := by
      have : sq * (μ ^ (1 / 2 : ℝ) * 2) = 2 * Real.sqrt (2 / (3 * x)) * c ^ (1 / 3 : ℝ) := hs0
      linear_combination C0.re * Ihalf (-v) (c ^ (1 / 3 : ℝ) * σ) * this
    have e1 : sq * (C1.re * (μ ^ (5 / 2 : ℝ) * (-2 * Real.sqrt π * J32 v (c ^ (1 / 3 : ℝ) * σ)))) =
        (-2 * Real.sqrt (2 * π / (3 * x)) * C1.re) * c ^ (-(1 / 3) : ℝ) * J32 v (c ^ (1 / 3 : ℝ) * σ) := by
      have : sq * (μ ^ (5 / 2 : ℝ) * (-2 * Real.sqrt π)) = (-2 * Real.sqrt (2 * π / (3 * x))) * c ^ (-(1 / 3) : ℝ) := hs1
      linear_combination C1.re * J32 v (c ^ (1 / 3 : ℝ) * σ) * this
    have e2 : sq * (B1.re * (μ ^ (3 / 2 : ℝ) * (2 * Real.sqrt π * K1ker v (c ^ (1 / 3 : ℝ) * σ)))) =
        (2 * Real.sqrt (2 * π / (3 * x)) * B1.re) * K1ker v (c ^ (1 / 3 : ℝ) * σ) := by
      have : sq * (μ ^ (3 / 2 : ℝ) * (2 * Real.sqrt π)) = 2 * Real.sqrt (2 * π / (3 * x)) := hs2
      linear_combination B1.re * K1ker v (c ^ (1 / 3 : ℝ) * σ) * this
    rw [hre]
    simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
    linear_combination e0 + e1 + e2
  · calc |((sq : ℂ) * (eI * (Rm + E))).re| ≤ ‖(sq : ℂ) * (eI * (Rm + E))‖ := Complex.abs_re_le_norm _
      _ = sq * ‖Rm + E‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), heI, Complex.norm_exp]
        have : ((π : ℂ) * Complex.I / 4).re = 0 := by simp
        rw [this, Real.exp_zero, one_mul]
      _ ≤ sq * (‖Rm‖ + ‖E‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)

/-- Generic `Ẽ` decomposition for an arbitrary amplitude `B : ℂ → ℂ` and pieces `Ep = Mint + Rm + E`. -/
theorem upperIbp_etilde_decomp_gen {B : ℂ → ℂ} {δ c a ψ s₁ rs x Cpre Csub B1 : ℝ} {Ep Rm E : ℂ} {Hval : ℝ}
    (hc : 0 < c) (hx : 0 < x) (hs : 0 < s₁) (hah : -(s₁ ^ 2 / 2) ≤ a) (hσ : 0 ≤ sigmaDelta δ a)
    (hHank : (Hval : ℂ) = (Real.sqrt (2 * c / (3 * x)) : ℝ) * Complex.exp ((π : ℂ) * Complex.I / 4) * Ep)
    (hS5 : Ep = (∫ u : ℝ, modelAmp (sigmaDelta δ a) ψ (ahat a ψ c)
        (secC0 B (ahat a ψ c)) (secC1 B rs (ahat a ψ c) (sigmaDelta δ a : ℂ)) (secB1 B (ahat a ψ c))
        ((u : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase c a s₁ u) + Rm + E)
    (hB1 : B1 = (secB1 B (ahat a ψ c)).re) :
    ∃ R : ℝ, |R| ≤ Real.sqrt (2 * c / (3 * x)) * (‖Rm‖ + ‖E‖) ∧
      ∀ v τ : ℝ, v = -(c ^ (2 / 3 : ℝ) * (a + ψ / c)) / 2 ^ (2 / 3 : ℝ) → τ = c ^ (1 / 3 : ℝ) * sigmaDelta δ a →
        Hval - Cpre * c ^ (1 / 3 : ℝ) * Ihalf (-v) τ - Csub * c ^ (-(1 / 3) : ℝ) * J32 v τ -
            4 * π * Real.sqrt (2 * π / (3 * x)) * B1 * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0) =
          (2 * Real.sqrt (2 / (3 * x)) * (secC0 B (ahat a ψ c)).re - Cpre) * c ^ (1 / 3 : ℝ) * Ihalf (-v) τ +
          (-2 * Real.sqrt (2 * π / (3 * x)) * (secC1 B rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re - Csub) *
            c ^ (-(1 / 3) : ℝ) * J32 v τ +
          (2 * Real.sqrt (2 * π / (3 * x))) * B1 *
            (K1ker v τ - 2 * π * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0)) + R := by
  obtain ⟨R, hH, hR⟩ := upperIbp_regI_decomp_gen hc hx hs hah hσ hHank hS5
  refine ⟨R, hR, fun v τ hv hτ => ?_⟩
  rw [← hv, ← hτ, ← hB1] at hH
  rw [hH]; ring

/-- **Generic pointwise `Ẽ` clauses of `E4`** for an arbitrary amplitude `B : ℂ → ℂ` and pieces `Ep = Mint + Rm + E`. -/
theorem etilde_E4_point_gen (C₁ Cx : ℝ) (hC₁ : 1 ≤ C₁) (hCx : 0 ≤ Cx) {CK CV CS CR CE c₀ s₁ x₀ : ℝ} (hs₁ : 0 < s₁)
    (hs₁1 : s₁ ≤ 1) (hx₀ : 0 < x₀) (hCK : 0 ≤ CK) (hCV : 0 ≤ CV) (hCS : 0 ≤ CS) (hCR : 0 ≤ CR) (hCE : 0 ≤ CE)
    (hc₀ : 0 < c₀) :
    ∃ K Cg : ℝ, 0 ≤ K ∧ 2 ≤ Cg ∧
    ∀ {B : ℂ → ℂ} {δ c a ψ rs x Cpre Csub B1 B1k : ℝ} {Ep Rm E : ℂ} {Hval : ℝ} (v τ : ℝ),
      Real.exp 1 ≤ c → x₀ ≤ x → -(s₁ ^ 2 / 2) ≤ a → 0 ≤ sigmaDelta δ a → 0 ≤ δ →
      (Hval : ℂ) = (Real.sqrt (2 * c / (3 * x)) : ℝ) * Complex.exp ((π : ℂ) * Complex.I / 4) * Ep →
      Ep = (∫ u : ℝ, modelAmp (sigmaDelta δ a) ψ (ahat a ψ c)
        (secC0 B (ahat a ψ c)) (secC1 B rs (ahat a ψ c) (sigmaDelta δ a : ℂ)) (secB1 B (ahat a ψ c))
        ((u : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase c a s₁ u) + Rm + E →
      B1k = (secB1 B (ahat a ψ c)).re →
      v = -(c ^ (2 / 3 : ℝ) * (a + ψ / c)) / 2 ^ (2 / 3 : ℝ) → τ = c ^ (1 / 3 : ℝ) * sigmaDelta δ a →
      0 < τ → τ < 1 →
      |2 * Real.sqrt (2 / (3 * x)) * (secC0 B (ahat a ψ c)).re - Cpre| ≤ C₁ * c⁻¹ →
      |-2 * Real.sqrt (2 * π / (3 * x)) * (secC1 B rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re - Csub| ≤
        C₁ * (δ + c⁻¹) →
      δ ≤ C₁ * c⁻¹ * Real.log c → |B1 - B1k| ≤ C₁ * c⁻¹ → |B1| ≤ C₁ * c ^ (-(2 / 3) : ℝ) →
      2 * Real.sqrt (2 * π / (3 * x)) ≤ Cx → a + ψ / c ≤ s₁ ^ 2 / 2 →
      (∀ h : ℝ, 0 < h → h ≤ s₁ / 2 → ‖Rm‖ ≤ remLineRHS CK s₁ c (a + ψ / c) h) →
      (∀ s₀ : ℝ, 0 < s₀ → a + ψ / c = -(s₀ ^ 2) → 2 ≤ c * s₀ ^ 3 → ‖Rm‖ ≤ saddleRHS CV CS s₁ c s₀) →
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
  obtain ⟨CI, hCI, hIJ⟩ := ihalf_j32_envelope
  obtain ⟨CK1, hCK1, hKK⟩ := k1ker_envelope
  obtain ⟨Cl, hCl, hlobe⟩ := e4bLobe
  obtain ⟨Cm, hCm0, hRm⟩ := hRem_mid (CK := CK) (CR := CR) (CE := CE) (c₀ := c₀) (x₀ := x₀) hs₁ hs₁1 hx₀ hCK hCR hCE hc₀
  obtain ⟨Cs, hCs0, hRs⟩ := hRem_gt (CV := CV) (CS := CS) (CR := CR) (CE := CE) (c₀ := c₀) (x₀ := x₀) hs₁ hx₀ hCV hCS hCR hCE hc₀
  obtain ⟨Clb, hClb0, hRlb⟩ := hRem_lobe (CK := CK) (CR := CR) (CE := CE) (c₀ := c₀) (x₀ := x₀) hs₁ hs₁1 hx₀ hCK hCR hCE hc₀
  set C₁' : ℝ := max (2 * C₁) (max Cm (max Cs Clb)) with hC₁'def
  have hC₁'1 : 1 ≤ C₁' := (by linarith only [hC₁] : (1 : ℝ) ≤ 2 * C₁).trans (le_max_left _ _)
  have h2C_le : 2 * C₁ ≤ C₁' := le_max_left _ _
  have hCm_le : Cm ≤ C₁' := (le_max_left _ _).trans (le_max_right _ _)
  have hCs_le : Cs ≤ C₁' := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hClb_le : Clb ≤ C₁' := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  set Cg : ℝ := max 2 (max Cl 1) with hCgdef
  have hCg2 : 2 ≤ Cg := le_max_left _ _
  have hCg1 : 1 ≤ Cg := (by norm_num : (1 : ℝ) ≤ 2).trans hCg2
  have hClle : Cl ≤ Cg := (le_max_left _ _).trans (le_max_right _ _)
  set Cg_gt : ℝ := C₁' + CI + CK1 with hCgtdef
  set Cg_lb : ℝ := C₁' + Cl + CK1 with hClbdef
  have hCgt1 : 1 ≤ Cg_gt := by linarith only [hC₁'1, hCI, hCK1]
  have hClb1 : 1 ≤ Cg_lb := by linarith only [hC₁'1, hCl, hCK1]
  set Kg : ℝ := Cg_gt * Cg_gt + Cg_gt * Cg_gt * (3 * Cg_gt + 2) + Cx * Cg_gt * Cg_gt + Cg_gt with hKgdef
  set Kl : ℝ := Cg_lb * Cg_lb + Cg_lb * Cg_lb * (2 * Cg_lb + 1) + Cx * Cg_lb * Cg_lb + Cg_lb with hKldef
  refine ⟨max Kg Kl + 30 * π * Cx * C₁, Cg, by have := Real.pi_pos; positivity, hCg2, ?_⟩
  intro B δ c a ψ rs x Cpre Csub B1 B1k Ep Rm E Hval v τ hc hx hah hσ hδ0 hHank hS5 hB1k hv hτ hτ0 hτ1
    hP hS hδ hBd hB hOx hahs hline hsad hEb
  have hc0 : 0 < c := lt_of_lt_of_le (Real.exp_pos 1) hc
  have hx0 : 0 < x := lt_of_lt_of_le hx₀ hx
  have hc1 : 1 ≤ c := ((Real.add_one_le_exp 1).trans hc).trans' (by norm_num)
  have hci : 0 ≤ c⁻¹ := by positivity
  have hqnn : 0 ≤ c ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
  have hpi : 0 < π := Real.pi_pos
  have hBk : |B1k| ≤ 2 * C₁ * c ^ (-(2 / 3) : ℝ) := by
    have h1 : |B1k| ≤ |B1| + |B1 - B1k| := by
      have h3 := abs_sub_abs_le_abs_sub B1k B1
      linarith only [abs_sub_comm B1k B1, h3, abs_nonneg B1]
    have h2 : C₁ * c⁻¹ ≤ C₁ * c ^ (-(2 / 3) : ℝ) := mul_le_mul_of_nonneg_left (inv_le_rpow_two_thirds' hc1) (by linarith only [hC₁])
    linarith only [h1, hB, hBd, h2]
  obtain ⟨R, hR, hid⟩ := upperIbp_etilde_decomp_gen (Cpre := Cpre) (Csub := Csub) hc0 hx0 hs₁ hah hσ hHank hS5 hB1k
  have hid' := hid v τ hv hτ
  obtain ⟨hq2, hq3, hq4, hqi, -⟩ := q_powers hc0
  set q : ℝ := c ^ (-(1 / 3) : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hc0 _
  have hq1 : q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hL : 1 ≤ Real.log c := by have := Real.log_le_log (Real.exp_pos 1) hc; rwa [Real.log_exp] at this
  have hL0 : 0 ≤ Real.log c := by linarith only [hL]
  have hLq : Real.log c * q ^ 2 ≤ 2 := by rw [hq2]; exact log_le_rpow_two_thirds hc0
  have hC1_le : C₁ ≤ C₁' := (by linarith only [hC₁] : C₁ ≤ 2 * C₁).trans h2C_le
  rw [← hq3] at hP hS hδ
  rw [← hq2] at hBk
  refine ⟨fun hv1 => ?_, fun hv1 => ?_⟩
  · -- `v > -1`
    obtain ⟨hIb, hJb⟩ := hIJ τ hτ0 hτ1 v hv1
    obtain ⟨hKb, -⟩ := hKK τ v hτ0 hτ1.le
    set Wm : ℝ := (1 + max v 0) ^ (-(1 / 2) : ℝ) with hWm
    set Wp : ℝ := (1 + max v 0) ^ (1 / 2 : ℝ) with hWp
    have hm0 : 0 ≤ max v 0 := le_max_right _ _
    have hWm0 : 0 < Wm := Real.rpow_pos_of_pos (by linarith only [hm0]) _
    have hWm1 : Wm ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hm0]) (by norm_num)
    have hWp0 : 0 ≤ Wp := Real.rpow_nonneg (by linarith only [hm0]) _
    have hE0 : 0 ≤ Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0)) := (Real.exp_pos _).le
    have hZ0 : 0 ≤ q ^ 2 * Wm + q ^ 3 + q ^ 4 * Real.log c * Wp * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0)) := by positivity
    have hRem : Real.sqrt (2 * c / (3 * x)) * (‖Rm‖ + ‖E‖) ≤
        C₁' * (q ^ 2 * Wm + q ^ 3 + q ^ 4 * Real.log c * Wp * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0))) := by
      have h3 : 0 ≤ q ^ 4 * Real.log c * Wp * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0)) := by positivity
      rcases le_or_gt v 2 with hv2 | hv2
      · have h1 := hRm hc hx hv hv2 hline hEb; rw [← hq2, ← hq3] at h1
        exact h1.trans (mul_le_mul hCm_le (by linarith only [h3]) (by positivity) (by linarith only [hC₁'1]))
      · have h1 := hRs hc hx hv hv2 hsad hEb; rw [← hq2, ← hq3] at h1
        exact h1.trans (mul_le_mul hCs_le (by linarith only [h3]) (by positivity) (by linarith only [hC₁'1]))
    have hP' : |2 * Real.sqrt (2 / (3 * x)) * (secC0 B (ahat a ψ c)).re - Cpre| ≤ Cg_gt * q ^ 3 :=
      hP.trans (mul_le_mul_of_nonneg_right (by linarith only [hC1_le, hCI, hCK1]) (by positivity))
    have hS' : |-2 * Real.sqrt (2 * π / (3 * x)) * (secC1 B rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re - Csub| ≤
        Cg_gt * (δ + q ^ 3) :=
      hS.trans (mul_le_mul_of_nonneg_right (by linarith only [hC1_le, hCI, hCK1]) (by positivity))
    have hδ' : δ ≤ Cg_gt * q ^ 3 * Real.log c :=
      hδ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hC1_le, hCI, hCK1]) (by positivity)) hL0)
    have hB' : |B1k| ≤ Cg_gt * q ^ 2 :=
      hBk.trans (mul_le_mul_of_nonneg_right (by linarith only [h2C_le, hCI, hCK1]) (by positivity))
    have hK' : |K1ker v τ - 2 * π * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0)| ≤ Cg_gt * Wm :=
      (hKb hv1).trans (mul_le_mul_of_nonneg_right (by linarith only [hCI, hCK1, hC₁'1]) hWm0.le)
    have hI' : |Ihalf (-v) τ| ≤ Cg_gt * Wm :=
      hIb.trans (mul_le_mul_of_nonneg_right (by linarith only [hCI, hCK1, hC₁'1]) hWm0.le)
    have hJ' : |J32 v τ| ≤ Cg_gt * (Wp * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0)) + Wm * Wm) :=
      hJb.trans (mul_le_mul_of_nonneg_right (by linarith only [hCI, hCK1, hC₁'1]) (by positivity))
    have hR' : |R| ≤ Cg_gt * (q ^ 2 * Wm + q ^ 3 + q ^ 4 * Real.log c * Wp * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0))) :=
      hR.trans (hRem.trans (mul_le_mul_of_nonneg_right (by linarith only [hCI, hCK1]) hZ0))
    rw [← hqi] at hid'
    have H := etilde_bound_arith (C := Cg_gt) (Cx := Cx) (q := q) (Wm := Wm) (Wp := Wp)
      (E := Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0))) (L := Real.log c) (δ := δ)
      hCgt1 hCx hq0 hq1 hWm0 hWm1 hWp0 hE0 hL hLq hδ' hP' hS' hB' hK' hI' hJ' hR'
      (by rw [abs_of_nonneg (by positivity)]; exact hOx) hid'
    rw [hq2, hq3, hq4, hqi] at H
    set W : ℝ := c ^ (-(2 / 3) : ℝ) * (1 + max v 0) ^ (-(1 / 2) : ℝ) + c⁻¹ +
      c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + max v 0) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0)) with hW
    have hW1 : 0 ≤ c ^ (-(2 / 3) : ℝ) * (1 + max v 0) ^ (-(1 / 2) : ℝ) := by positivity
    have hW3 : 0 ≤ c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + max v 0) ^ (1 / 2 : ℝ) *
        Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0)) := by positivity
    have hWc : c⁻¹ ≤ W := by rw [hW]; linarith only [hW1, hW3]
    have hW0 : 0 ≤ W := hci.trans hWc
    set X : ℝ := 4 * π * Real.sqrt (2 * π / (3 * x)) with hX
    have hX0 : 0 ≤ X := by positivity
    have hXle : X ≤ 2 * π * Cx := by rw [hX]; nlinarith only [hOx, hpi]
    have e : Hval - Cpre * c ^ (1 / 3 : ℝ) * Ihalf (-v) τ - Csub * c ^ (-(1 / 3) : ℝ) * J32 v τ -
        4 * π * Real.sqrt (2 * π / (3 * x)) * B1 * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0) =
        (Hval - Cpre * c ^ (1 / 3 : ℝ) * Ihalf (-v) τ - Csub * c ^ (-(1 / 3) : ℝ) * J32 v τ -
          4 * π * Real.sqrt (2 * π / (3 * x)) * B1k * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0)) +
        X * (B1k - B1) * (airyAi (-v) * airyAi' (-v)) * (if 1 ≤ v then 1 else 0) := by rw [hX]; ring
    have hd : |X * (B1k - B1) * (airyAi (-v) * airyAi' (-v)) * (if 1 ≤ v then 1 else 0)| ≤ 2 * π * Cx * (C₁ * c⁻¹) * 15 := by
      by_cases h1v : 1 ≤ v
      · simp only [h1v, ↓reduceIte, mul_one]
        rw [abs_mul, abs_mul, abs_of_nonneg hX0, abs_sub_comm]
        exact mul_le_mul (mul_le_mul hXle hBd (abs_nonneg _) (by positivity))
          (abs_airy_prod_le (by linarith only [h1v])) (abs_nonneg _) (by positivity)
      · simp only [h1v, ↓reduceIte, mul_zero, abs_zero]; positivity
    rw [e]; refine (abs_add_le _ _).trans ?_
    have h1 : |Hval - Cpre * c ^ (1 / 3 : ℝ) * Ihalf (-v) τ - Csub * c ^ (-(1 / 3) : ℝ) * J32 v τ -
          4 * π * Real.sqrt (2 * π / (3 * x)) * B1k * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0)| ≤
        max Kg Kl * W := H.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hW0)
    have h2 : 2 * π * Cx * (C₁ * c⁻¹) * 15 ≤ 30 * π * Cx * C₁ * W := by
      rw [show 2 * π * Cx * (C₁ * c⁻¹) * 15 = 30 * π * Cx * C₁ * c⁻¹ by ring]
      exact mul_le_mul_of_nonneg_left hWc (by positivity)
    nlinarith only [h1, hd, h2]
  · -- `v ≤ -1`
    set G : ℝ := Real.exp (-(|v| ^ (3 / 2 : ℝ) / Cg)) with hGdef
    have hG0 : 0 ≤ G := (Real.exp_pos _).le
    have hY0 : 0 ≤ c ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hc0.le _
    have hIJ := hlobe τ hτ0 hτ1 v hv1
    have hClG : Real.exp (-(|v| ^ (3 / 2 : ℝ) / Cl)) ≤ G := Real.exp_le_exp.mpr (by
      have hp : 0 ≤ |v| ^ (3 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
      have := div_le_div_of_nonneg_left hp hCl hClle; linarith only [this])
    have hIb : |Ihalf (-v) τ| ≤ Cl * G := by nlinarith only [hIJ, hClG, hCl, abs_nonneg (J32 v τ)]
    have hJb : |J32 v τ| ≤ Cl * G := by nlinarith only [hIJ, hClG, hCl, abs_nonneg (Ihalf (-v) τ)]
    obtain ⟨-, hKb⟩ := hKK τ v hτ0 hτ1.le
    have hKG : Real.exp (-(|v| ^ (3 / 2 : ℝ))) ≤ G := Real.exp_le_exp.mpr (by
      have hp : 0 ≤ |v| ^ (3 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
      have h1 : |v| ^ (3 / 2 : ℝ) / Cg ≤ |v| ^ (3 / 2 : ℝ) := by rw [div_le_iff₀ (by linarith only [hCg1])]; nlinarith only [hp, hCg1]
      linarith only [h1])
    have hK' : |K1ker v τ - 2 * π * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0)| ≤ Cg_lb * G := by
      have hvn : ¬ (1 ≤ v) := by linarith only [hv1]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hvn), mul_zero, sub_zero]
      exact (hKb hv1).trans ((mul_le_mul_of_nonneg_left hKG hCK1.le).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hC₁'1, hCl]) hG0))
    have hI' : |Ihalf (-v) τ| ≤ Cg_lb * G := hIb.trans (mul_le_mul_of_nonneg_right (by linarith only [hC₁'1, hCK1]) hG0)
    have hJ' : |J32 v τ| ≤ Cg_lb * G := hJb.trans (mul_le_mul_of_nonneg_right (by linarith only [hC₁'1, hCK1]) hG0)
    have hP' : |2 * Real.sqrt (2 / (3 * x)) * (secC0 B (ahat a ψ c)).re - Cpre| ≤ Cg_lb * q ^ 3 :=
      hP.trans (mul_le_mul_of_nonneg_right (by linarith only [hC1_le, hCl, hCK1]) (by positivity))
    have hS' : |-2 * Real.sqrt (2 * π / (3 * x)) * (secC1 B rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re - Csub| ≤
        Cg_lb * (δ + q ^ 3) :=
      hS.trans (mul_le_mul_of_nonneg_right (by linarith only [hC1_le, hCl, hCK1]) (by positivity))
    have hδ' : δ ≤ Cg_lb * q ^ 3 * Real.log c :=
      hδ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hC1_le, hCl, hCK1]) (by positivity)) hL0)
    have hB' : |B1k| ≤ Cg_lb * q ^ 2 :=
      hBk.trans (mul_le_mul_of_nonneg_right (by linarith only [h2C_le, hCl, hCK1]) (by positivity))
    have hR2G : Real.exp (-(|v| ^ (3 / 2 : ℝ) / 2)) ≤ G := Real.exp_le_exp.mpr (by
      have hp : 0 ≤ |v| ^ (3 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
      have := div_le_div_of_nonneg_left hp (by norm_num : (0 : ℝ) < 2) hCg2; linarith only [this])
    have hR' : |R| ≤ Cg_lb * (q ^ 2 * G + c ^ (-(3 / 2) : ℝ)) := by
      have h1 := hRlb hc hx hv hv1 hahs hline hEb; rw [← hq2] at h1
      have h2 : q ^ 2 * Real.exp (-(|v| ^ (3 / 2 : ℝ) / 2)) ≤ q ^ 2 * G := mul_le_mul_of_nonneg_left hR2G (by positivity)
      have h3 : Clb * (q ^ 2 * Real.exp (-(|v| ^ (3 / 2 : ℝ) / 2)) + c ^ (-(3 / 2) : ℝ)) ≤
          Clb * (q ^ 2 * G + c ^ (-(3 / 2) : ℝ)) := mul_le_mul_of_nonneg_left (by linarith only [h2]) hClb0
      exact hR.trans (h1.trans (h3.trans (mul_le_mul_of_nonneg_right (by linarith only [hClb_le, hCl, hCK1]) (by positivity))))
    rw [← hqi] at hid'
    have H := etilde_bound_arith_lobe (C := Cg_lb) (Cx := Cx) (q := q) (G := G) (Y := c ^ (-(3 / 2) : ℝ))
      (L := Real.log c) (δ := δ) hClb1 hCx hq0 hq1 hG0 hY0 hL hLq hδ' hP' hS' hB' hK' hI' hJ' hR'
      (by rw [abs_of_nonneg (by positivity)]; exact hOx) hid'
    rw [hq2, hqi] at H
    have hv1' : ¬ (1 ≤ v) := by intro h; linarith only [h, hv1]
    rw [ite_eq_right_iff.mpr (fun h => absurd h hv1'), mul_zero]
    rw [ite_eq_right_iff.mpr (fun h => absurd h hv1'), mul_zero] at H
    refine H.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : 0 ≤ 30 * π * Cx * C₁ := by positivity
    linarith only [le_max_right Kg Kl, this]

end

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.etilde_E4_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms etilde_E4_point

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.etilde_E4_point_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms etilde_E4_point_gen

end FormalResearch.ModularBootstrap.FiveTerm
