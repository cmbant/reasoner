module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpRegI
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpEtildeBound
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpEnvelope
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpK1
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimatesA5

/-!
# The pointwise `Ẽ` clauses of `E4` from the named inputs (`cts:regI-vdC`)

**Proved (assembly of exact identities and real arithmetic).**  At a fixed point `(P, c, d, x)` with `v = -c^{2/3} â / 2^{2/3}`,
`τ = c^{1/3} σ_δ(a)`, `0 < τ < 1`, `q = c^{-1/3}`:  the Hankel identity (`hHank`), the S5 identity, and the named estimates

* `P`-link: `|2√(2/(3x)) Re C₀ - C_pre| ≤ C q³` (the `k`-link `cpreExp_k_close` plus `C_pre = cpreExp δ c c`),
* `S`-link: `|-2√(2π/(3x)) Re C₁ - C^up_sub| ≤ C (δ + q³)` (BC precision), `δ ≤ C q³ log c`,
* `B`-link: `|B₁| ≤ C q²` (BC precision, `k`-link),
* the remainder bound S7: `√(2c/(3x)) (‖remInt‖ + ‖E‖) ≤ C (q² W_- + q³ + q⁴ L W_+ e^{-2^{2/3} τ v_+})` (`v > -1`),
  resp. `C (q² e^{-|v|^{3/2}/C} + q^{9/2})` (`v ≤ -1`),

imply the two `Ẽ` clauses of `E4` (`etilde_clause_gt`, `etilde_clause_lobe`).  The special-function envelopes are proved
(`ihalf_j32_envelope`, `k1ker_envelope`, `e4bLobe`).
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign FormalResearch.Special

noncomputable section

/-- Powers of `q = c^{-1/3}`. -/
lemma q_powers {c : ℝ} (hc : 0 < c) :
    (c ^ (-(1 / 3) : ℝ)) ^ 2 = c ^ (-(2 / 3) : ℝ) ∧ (c ^ (-(1 / 3) : ℝ)) ^ 3 = c⁻¹ ∧
      (c ^ (-(1 / 3) : ℝ)) ^ 4 = c ^ (-(4 / 3) : ℝ) ∧ (c ^ (-(1 / 3) : ℝ))⁻¹ = c ^ (1 / 3 : ℝ) ∧
      (c ^ (-(1 / 3) : ℝ)) ^ 9 = c ^ (-3 : ℝ) := by
  have hp : ∀ n : ℕ, (c ^ (-(1 / 3) : ℝ)) ^ n = c ^ (-(1 / 3) * (n : ℝ)) := fun n => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hp]; norm_num
  · rw [hp, show (-(1 / 3) * ((3 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  · rw [hp]; norm_num
  · rw [← Real.rpow_neg hc.le]; norm_num
  · rw [hp]; norm_num

/-- `log c ≤ (3/2) c^{2/3}`. -/
lemma log_le_rpow_two_thirds {c : ℝ} (hc : 0 < c) : Real.log c * c ^ (-(2 / 3) : ℝ) ≤ 2 := by
  have h := Real.log_le_rpow_div hc.le (by norm_num : (0 : ℝ) < 2 / 3)
  have hp : 0 < c ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hc _
  have e : c ^ (2 / 3 : ℝ) * c ^ (-(2 / 3) : ℝ) = 1 := by
    rw [← Real.rpow_add hc]; norm_num
  calc Real.log c * c ^ (-(2 / 3) : ℝ) ≤ (c ^ (2 / 3 : ℝ) / (2 / 3)) * c ^ (-(2 / 3) : ℝ) :=
        mul_le_mul_of_nonneg_right h hp.le
    _ = 3 / 2 * (c ^ (2 / 3 : ℝ) * c ^ (-(2 / 3) : ℝ)) := by ring
    _ ≤ 2 := by rw [e]; norm_num

/-- **The `v > -1` clause of `E4` for `Ẽ`.**  Class: proved from the exact decomposition `upperIbp_etilde_decomp`, the
special-function envelopes (`ihalf_j32_envelope`, `k1ker_envelope`) and the named estimates (`hP`, `hS`, `hδ`, `hB`, `hRem`).
The constant `K` depends only on the constants `C₁, Cx` of the named estimates. -/
theorem etilde_clause_gt (C₁ Cx : ℝ) (hC₁ : 1 ≤ C₁) (hCx : 0 ≤ Cx) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {δ k c a ψ s₁ rs x Cpre Csub B1 : ℝ} {F ψt : ℂ → ℂ} {E : ℂ} {Hval : ℝ} (v τ : ℝ),
      Real.exp 1 ≤ c → 0 < x → 0 < s₁ → -(s₁ ^ 2 / 2) ≤ a → 0 ≤ sigmaDelta δ a → 0 ≤ δ →
      (Hval : ℂ) = (Real.sqrt (2 * c / (3 * x)) : ℝ) * Complex.exp ((π : ℂ) * Complex.I / 4) *
        edgePieces δ k c a s₁ F →
      edgePieces δ k c a s₁ F = modelInt δ k c a ψ s₁ rs F ψt + remInt δ k c a ψ s₁ rs F ψt + E →
      B1 = (secB1 (ampBa δ k F ψt a) (ahat a ψ c)).re →
      v = -(c ^ (2 / 3 : ℝ) * (a + ψ / c)) / 2 ^ (2 / 3 : ℝ) → τ = c ^ (1 / 3 : ℝ) * sigmaDelta δ a →
      0 < τ → τ < 1 → -1 < v →
      |2 * Real.sqrt (2 / (3 * x)) * (secC0 (ampBa δ k F ψt a) (ahat a ψ c)).re - Cpre| ≤ C₁ * c⁻¹ →
      |-2 * Real.sqrt (2 * π / (3 * x)) * (secC1 (ampBa δ k F ψt a) rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re - Csub| ≤
        C₁ * (δ + c⁻¹) →
      δ ≤ C₁ * c⁻¹ * Real.log c → |B1| ≤ C₁ * c ^ (-(2 / 3) : ℝ) →
      2 * Real.sqrt (2 * π / (3 * x)) ≤ Cx →
      Real.sqrt (2 * c / (3 * x)) * (‖remInt δ k c a ψ s₁ rs F ψt‖ + ‖E‖) ≤
        C₁ * (c ^ (-(2 / 3) : ℝ) * (1 + max v 0) ^ (-(1 / 2) : ℝ) + c⁻¹ +
          c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + max v 0) ^ (1 / 2 : ℝ) *
            Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0))) →
      |Hval - Cpre * c ^ (1 / 3 : ℝ) * Ihalf (-v) τ - Csub * c ^ (-(1 / 3) : ℝ) * J32 v τ -
          4 * π * Real.sqrt (2 * π / (3 * x)) * B1 * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0)| ≤
        K * (c ^ (-(2 / 3) : ℝ) * (1 + max v 0) ^ (-(1 / 2) : ℝ) + c⁻¹ +
          c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + max v 0) ^ (1 / 2 : ℝ) *
            Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0))) := by
  obtain ⟨CI, hCI, hIJ⟩ := ihalf_j32_envelope
  obtain ⟨CK, hCK, hKK⟩ := k1ker_envelope
  set C : ℝ := C₁ + CI + CK with hCdef
  have hC1 : 1 ≤ C := by linarith only [hC₁, hCI, hCK]
  refine ⟨C * C + C * C * (3 * C + 2) + Cx * C * C + C, by positivity, ?_⟩
  intro δ k c a ψ s₁ rs x Cpre Csub B1 F ψt E Hval v τ hc hx hs hah hσ hδ0 hHank hS5 hB1 hv hτ hτ0 hτ1 hv1
    hP hS hδ hB hOx hRem
  have hc0 : 0 < c := lt_of_lt_of_le (Real.exp_pos 1) hc
  have hc1 : 1 ≤ c := (Real.add_one_le_exp 1).trans hc |>.trans' (by norm_num)
  obtain ⟨R, hR, hid⟩ := upperIbp_etilde_decomp (Cpre := Cpre) (Csub := Csub) hc0 hx hs hah hσ hHank hS5 hB1
  have hid' := hid v τ hv hτ
  obtain ⟨hq2, hq3, hq4, hqi, -⟩ := q_powers hc0
  set q : ℝ := c ^ (-(1 / 3) : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hc0 _
  have hq1 : q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hL : 1 ≤ Real.log c := by
    have := Real.log_le_log (Real.exp_pos 1) hc
    rwa [Real.log_exp] at this
  have hLq : Real.log c * q ^ 2 ≤ 2 := by rw [hq2]; exact log_le_rpow_two_thirds hc0
  obtain ⟨hIb, hJb⟩ := hIJ τ hτ0 hτ1 v hv1
  obtain ⟨hKb, -⟩ := hKK τ v hτ0 hτ1.le
  have hKb' := hKb hv1
  set Wm : ℝ := (1 + max v 0) ^ (-(1 / 2) : ℝ) with hWm
  set Wp : ℝ := (1 + max v 0) ^ (1 / 2 : ℝ) with hWp
  have hm0 : 0 ≤ max v 0 := le_max_right _ _
  have hWm0 : 0 < Wm := Real.rpow_pos_of_pos (by linarith only [hm0]) _
  have hWm1 : Wm ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hm0]) (by norm_num)
  have hWp0 : 0 ≤ Wp := Real.rpow_nonneg (by linarith only [hm0]) _
  have hE0 : 0 ≤ Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0)) := (Real.exp_pos _).le
  rw [← hq3] at hP hS hδ
  rw [← hq3, ← hq2, ← hq4] at hRem
  rw [← hq2] at hB
  have hP' : |2 * Real.sqrt (2 / (3 * x)) * (secC0 (ampBa δ k F ψt a) (ahat a ψ c)).re - Cpre| ≤ C * q ^ 3 :=
    hP.trans (mul_le_mul_of_nonneg_right (by linarith only [hCI, hCK]) (by positivity))
  have hS' : |-2 * Real.sqrt (2 * π / (3 * x)) * (secC1 (ampBa δ k F ψt a) rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re - Csub| ≤
      C * (δ + q ^ 3) :=
    hS.trans (mul_le_mul_of_nonneg_right (by linarith only [hCI, hCK]) (by positivity))
  have hδ' : δ ≤ C * q ^ 3 * Real.log c :=
    hδ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hCI, hCK]) (by positivity))
      (by linarith only [hL]))
  have hB' : |B1| ≤ C * q ^ 2 :=
    hB.trans (mul_le_mul_of_nonneg_right (by linarith only [hCI, hCK]) (by positivity))
  have hK' : |K1ker v τ - 2 * π * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0)| ≤ C * Wm :=
    hKb'.trans (mul_le_mul_of_nonneg_right (by linarith only [hCI, hCK, hC₁]) hWm0.le)
  have hI' : |Ihalf (-v) τ| ≤ C * Wm :=
    hIb.trans (mul_le_mul_of_nonneg_right (by linarith only [hCI, hCK, hC₁]) hWm0.le)
  have hJ' : |J32 v τ| ≤ C * (Wp * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0)) + Wm * Wm) :=
    hJb.trans (mul_le_mul_of_nonneg_right (by linarith only [hCI, hCK, hC₁]) (by positivity))
  have hL0 : 0 ≤ Real.log c := by linarith only [hL]
  have hZ0 : 0 ≤ q ^ 2 * Wm + q ^ 3 + q ^ 4 * Real.log c * Wp * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0)) := by
    have h1 : 0 ≤ q ^ 2 * Wm := mul_nonneg (sq_nonneg q) hWm0.le
    have h2 : 0 ≤ q ^ 3 := pow_nonneg hq0.le 3
    have h3 : 0 ≤ q ^ 4 * Real.log c * Wp * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hq0.le 4) hL0) hWp0) hE0
    linarith only [h1, h2, h3]
  have hR' : |R| ≤ C * (q ^ 2 * Wm + q ^ 3 + q ^ 4 * Real.log c * Wp * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0))) :=
    hR.trans (hRem.trans (mul_le_mul_of_nonneg_right (by linarith only [hCI, hCK]) hZ0))
  rw [← hqi] at hid'
  have key := etilde_bound_arith (C := C) (Cx := Cx) (q := q) (Wm := Wm) (Wp := Wp)
    (E := Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0))) (L := Real.log c) (δ := δ) hC1 hCx hq0 hq1 hWm0 hWm1 hWp0 hE0 hL hLq
    hδ' hP' hS' hB' hK' hI' hJ' hR' (by rw [abs_of_nonneg (by positivity)]; exact hOx) hid'
  rw [hq2, hq3, hq4, hqi] at key
  exact key

/-- Arithmetic of the lobe clause: `|Ẽ| ≤ K (q² G + Y)` from the named estimates (`G` = the lobe decay factor, `Y = c^{-3/2}`). -/
theorem etilde_bound_arith_lobe {C Cx q G Y L δ dP dS B Kd I J R Ox Ee : ℝ} (hC : 1 ≤ C) (hCx : 0 ≤ Cx)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hG : 0 ≤ G) (hY : 0 ≤ Y) (hL : 1 ≤ L) (hLq : L * q ^ 2 ≤ 2)
    (hδ : δ ≤ C * q ^ 3 * L)
    (hP : |dP| ≤ C * q ^ 3) (hS : |dS| ≤ C * (δ + q ^ 3)) (hB : |B| ≤ C * q ^ 2) (hK : |Kd| ≤ C * G)
    (hI : |I| ≤ C * G) (hJ : |J| ≤ C * G) (hR : |R| ≤ C * (q ^ 2 * G + Y))
    (hOx : |Ox| ≤ Cx) (hEe : Ee = dP * q⁻¹ * I + dS * q * J + Ox * B * Kd + R) :
    |Ee| ≤ (C * C + C * C * (2 * C + 1) + Cx * C * C + C) * (q ^ 2 * G + Y) := by
  have hC0 : 0 < C := by linarith only [hC]
  have hq2 : 0 < q ^ 2 := by positivity
  have hq3 : 0 < q ^ 3 := by positivity
  have hq4 : 0 < q ^ 4 := by positivity
  set Z : ℝ := q ^ 2 * G + Y with hZ
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  have hqG : 0 ≤ q ^ 2 * G := by positivity
  have hq42 : q ^ 4 ≤ q ^ 2 := by nlinarith only [hq1, hq2, hq0, (by nlinarith only [hq1, hq0] : q ^ 2 ≤ 1)]
  have hTP : |dP * q⁻¹ * I| ≤ C * C * (q ^ 2 * G) := by
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hq0)]
    calc |dP| * q⁻¹ * |I| = (|dP| * q⁻¹) * |I| := by ring
      _ ≤ (C * q ^ 3 * q⁻¹) * (C * G) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hP (inv_pos.mpr hq0).le) hI (abs_nonneg _) (by positivity)
      _ = C * C * (q ^ 2 * G) := by field_simp
  have hTS : |dS * q * J| ≤ C * C * (2 * C + 1) * (q ^ 2 * G) := by
    rw [abs_mul, abs_mul, abs_of_pos hq0]
    have hL0 : 0 ≤ L := by linarith only [hL]
    have h1 : |dS| ≤ C * (C * L + 1) * q ^ 3 := by
      refine hS.trans ?_
      have : δ + q ^ 3 ≤ (C * L + 1) * q ^ 3 := by nlinarith only [hδ, hq3]
      calc C * (δ + q ^ 3) ≤ C * ((C * L + 1) * q ^ 3) := mul_le_mul_of_nonneg_left this (by linarith only [hC])
        _ = C * (C * L + 1) * q ^ 3 := by ring
    have h2 : |dS| * q ≤ C * (C * L + 1) * q ^ 4 := by
      calc |dS| * q ≤ (C * (C * L + 1) * q ^ 3) * q := mul_le_mul_of_nonneg_right h1 hq0.le
        _ = C * (C * L + 1) * q ^ 4 := by ring
    have hcl : 0 ≤ C * (C * L + 1) := by positivity
    have h3 : |dS| * q * |J| ≤ (C * (C * L + 1) * q ^ 4) * (C * G) :=
      mul_le_mul h2 hJ (abs_nonneg _) (by positivity)
    have h4 : (C * L + 1) * q ^ 4 ≤ (2 * C + 1) * q ^ 2 := by
      have : L * q ^ 4 ≤ 2 * q ^ 2 := by
        have e : L * q ^ 4 = (L * q ^ 2) * q ^ 2 := by ring
        rw [e]; exact mul_le_mul_of_nonneg_right hLq hq2.le
      nlinarith only [this, hq42, hC0, mul_le_mul_of_nonneg_left this hC0.le]
    calc |dS| * q * |J| ≤ (C * (C * L + 1) * q ^ 4) * (C * G) := h3
      _ = C * C * (((C * L + 1) * q ^ 4) * G) := by ring
      _ ≤ C * C * (((2 * C + 1) * q ^ 2) * G) := by
          gcongr
      _ = C * C * (2 * C + 1) * (q ^ 2 * G) := by ring
  have hTO : |Ox * B * Kd| ≤ Cx * C * C * (q ^ 2 * G) := by
    rw [abs_mul, abs_mul]
    calc |Ox| * |B| * |Kd| ≤ Cx * (C * q ^ 2) * (C * G) :=
          mul_le_mul (mul_le_mul hOx hB (abs_nonneg _) hCx) hK (abs_nonneg _) (by positivity)
      _ = Cx * C * C * (q ^ 2 * G) := by ring
  have hTR : |R| ≤ C * Z := hR
  have hPm : q ^ 2 * G ≤ Z := by rw [hZ]; linarith only [hY]
  rw [hEe]
  calc |dP * q⁻¹ * I + dS * q * J + Ox * B * Kd + R|
      ≤ |dP * q⁻¹ * I| + |dS * q * J| + |Ox * B * Kd| + |R| := by
        have a := abs_add_le (dP * q⁻¹ * I + dS * q * J + Ox * B * Kd) R
        have b := abs_add_le (dP * q⁻¹ * I + dS * q * J) (Ox * B * Kd)
        have c := abs_add_le (dP * q⁻¹ * I) (dS * q * J)
        linarith only [a, b, c]
    _ ≤ C * C * (q ^ 2 * G) + C * C * (2 * C + 1) * (q ^ 2 * G) + Cx * C * C * (q ^ 2 * G) + C * Z := by
        linarith only [hTP, hTS, hTO, hTR]
    _ ≤ (C * C + C * C * (2 * C + 1) + Cx * C * C + C) * Z := by
        have h1 := mul_le_mul_of_nonneg_left hPm (by positivity : 0 ≤ C * C)
        have h2 := mul_le_mul_of_nonneg_left hPm (by positivity : 0 ≤ C * C * (2 * C + 1))
        have h3 := mul_le_mul_of_nonneg_left hPm (by positivity : 0 ≤ Cx * C * C)
        nlinarith only [h1, h2, h3]

/-- **The lobe clause (`v ≤ -1`) of `E4` for `Ẽ`.**  Class: proved from `upperIbp_etilde_decomp`, `e4bLobe`, `k1ker_envelope` and the
named estimates; the decay constant `Cg'` of the conclusion depends only on the decay constant `Cg` of the remainder bound `hRem`. -/
theorem etilde_clause_lobe (C₁ Cx Cg : ℝ) (hC₁ : 1 ≤ C₁) (hCx : 0 ≤ Cx) (hCg : 1 ≤ Cg) : ∃ K Cg' : ℝ, 0 ≤ K ∧ Cg ≤ Cg' ∧
    ∀ {δ k c a ψ s₁ rs x Cpre Csub B1 : ℝ} {F ψt : ℂ → ℂ} {E : ℂ} {Hval : ℝ} (v τ : ℝ),
      Real.exp 1 ≤ c → 0 < x → 0 < s₁ → -(s₁ ^ 2 / 2) ≤ a → 0 ≤ sigmaDelta δ a → 0 ≤ δ →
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
      Real.sqrt (2 * c / (3 * x)) * (‖remInt δ k c a ψ s₁ rs F ψt‖ + ‖E‖) ≤
        C₁ * (c ^ (-(2 / 3) : ℝ) * Real.exp (-(|v| ^ (3 / 2 : ℝ) / Cg)) + c ^ (-(3 / 2) : ℝ)) →
      |Hval - Cpre * c ^ (1 / 3 : ℝ) * Ihalf (-v) τ - Csub * c ^ (-(1 / 3) : ℝ) * J32 v τ -
          4 * π * Real.sqrt (2 * π / (3 * x)) * B1 * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0)| ≤
        K * (c ^ (-(2 / 3) : ℝ) * Real.exp (-(|v| ^ (3 / 2 : ℝ) / Cg')) + c ^ (-(3 / 2) : ℝ)) := by
  obtain ⟨Cl, hCl, hlobe⟩ := e4bLobe
  obtain ⟨CK, hCK, hKK⟩ := k1ker_envelope
  set Cg' : ℝ := max Cg (max Cl 1) with hCg'
  have hCg'1 : 1 ≤ Cg' := le_max_of_le_left hCg
  have hClle : Cl ≤ Cg' := le_max_of_le_right (le_max_left _ _)
  set C : ℝ := C₁ + Cl + CK with hCdef
  have hC1 : 1 ≤ C := by linarith only [hC₁, hCl, hCK]
  refine ⟨C * C + C * C * (2 * C + 1) + Cx * C * C + C, Cg', by positivity, le_max_left _ _, ?_⟩
  intro δ k c a ψ s₁ rs x Cpre Csub B1 F ψt E Hval v τ hc hx hs hah hσ hδ0 hHank hS5 hB1 hv hτ hτ0 hτ1 hv1
    hP hS hδ hB hOx hRem
  have hc0 : 0 < c := lt_of_lt_of_le (Real.exp_pos 1) hc
  have hc1 : 1 ≤ c := (Real.add_one_le_exp 1).trans hc |>.trans' (by norm_num)
  obtain ⟨R, hR, hid⟩ := upperIbp_etilde_decomp (Cpre := Cpre) (Csub := Csub) hc0 hx hs hah hσ hHank hS5 hB1
  have hid' := hid v τ hv hτ
  obtain ⟨hq2, hq3, hq4, hqi, -⟩ := q_powers hc0
  set q : ℝ := c ^ (-(1 / 3) : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hc0 _
  have hq1 : q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hL : 1 ≤ Real.log c := by
    have := Real.log_le_log (Real.exp_pos 1) hc
    rwa [Real.log_exp] at this
  have hL0 : 0 ≤ Real.log c := by linarith only [hL]
  have hLq : Real.log c * q ^ 2 ≤ 2 := by rw [hq2]; exact log_le_rpow_two_thirds hc0
  set G : ℝ := Real.exp (-(|v| ^ (3 / 2 : ℝ) / Cg')) with hGdef
  have hG0 : 0 ≤ G := (Real.exp_pos _).le
  have hY0 : 0 ≤ c ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hc0.le _
  have hvm : 1 ≤ |v| := by rw [abs_of_nonpos (by linarith only [hv1])]; linarith only [hv1]
  have hmono : ∀ C' : ℝ, 1 ≤ C' → C' ≤ Cg' → Real.exp (-(|v| ^ (3 / 2 : ℝ) / C')) ≤ G := by
    intro C' hC'1 hC'le
    refine Real.exp_le_exp.mpr ?_
    have hp : 0 ≤ |v| ^ (3 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
    have : |v| ^ (3 / 2 : ℝ) / Cg' ≤ |v| ^ (3 / 2 : ℝ) / C' :=
      div_le_div_of_nonneg_left hp (by linarith only [hC'1]) hC'le
    linarith only [this]
  obtain ⟨hIJ, -⟩ : (|Ihalf (-v) τ| + |J32 v τ| ≤ Cl * Real.exp (-(|v| ^ (3 / 2 : ℝ) / Cl))) ∧ True :=
    ⟨hlobe τ hτ0 hτ1 v hv1, trivial⟩
  have hClG : Real.exp (-(|v| ^ (3 / 2 : ℝ) / Cl)) ≤ Real.exp (-(|v| ^ (3 / 2 : ℝ) / Cg')) := by
    refine Real.exp_le_exp.mpr ?_
    have hp : 0 ≤ |v| ^ (3 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
    have : |v| ^ (3 / 2 : ℝ) / Cg' ≤ |v| ^ (3 / 2 : ℝ) / Cl := div_le_div_of_nonneg_left hp hCl hClle
    linarith only [this]
  have hIb : |Ihalf (-v) τ| ≤ Cl * G := by
    have := abs_nonneg (J32 v τ)
    nlinarith only [hIJ, hClG, hCl, this]
  have hJb : |J32 v τ| ≤ Cl * G := by
    have := abs_nonneg (Ihalf (-v) τ)
    nlinarith only [hIJ, hClG, hCl, this]
  obtain ⟨-, hKb⟩ := hKK τ v hτ0 hτ1.le
  have hKb' := hKb hv1
  have hKG : Real.exp (-(|v| ^ (3 / 2 : ℝ))) ≤ G := by
    refine Real.exp_le_exp.mpr ?_
    have hp : 0 ≤ |v| ^ (3 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
    have h1 : |v| ^ (3 / 2 : ℝ) / Cg' ≤ |v| ^ (3 / 2 : ℝ) := by
      rw [div_le_iff₀ (by linarith only [hCg'1])]; nlinarith only [hp, hCg'1]
    linarith only [h1]
  have hK' : |K1ker v τ - 2 * π * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0)| ≤ C * G := by
    have hvn : ¬ (1 ≤ v) := by linarith only [hv1]
    have e : (if 1 ≤ v then (1 : ℝ) else 0) = 0 := ite_eq_right hvn
    rw [e, mul_zero, sub_zero]
    calc |K1ker v τ| ≤ CK * Real.exp (-(|v| ^ (3 / 2 : ℝ))) := hKb'
      _ ≤ CK * G := mul_le_mul_of_nonneg_left hKG hCK.le
      _ ≤ C * G := mul_le_mul_of_nonneg_right (by linarith only [hC₁, hCl]) hG0
  have hI' : |Ihalf (-v) τ| ≤ C * G := hIb.trans (mul_le_mul_of_nonneg_right (by linarith only [hC₁, hCK]) hG0)
  have hJ' : |J32 v τ| ≤ C * G := hJb.trans (mul_le_mul_of_nonneg_right (by linarith only [hC₁, hCK]) hG0)
  rw [← hq3] at hP hS hδ
  rw [← hq2] at hB hRem
  have hP' : |2 * Real.sqrt (2 / (3 * x)) * (secC0 (ampBa δ k F ψt a) (ahat a ψ c)).re - Cpre| ≤ C * q ^ 3 :=
    hP.trans (mul_le_mul_of_nonneg_right (by linarith only [hCl, hCK]) (by positivity))
  have hS' : |-2 * Real.sqrt (2 * π / (3 * x)) * (secC1 (ampBa δ k F ψt a) rs (ahat a ψ c) (sigmaDelta δ a : ℂ)).re - Csub| ≤
      C * (δ + q ^ 3) :=
    hS.trans (mul_le_mul_of_nonneg_right (by linarith only [hCl, hCK]) (by positivity))
  have hδ' : δ ≤ C * q ^ 3 * Real.log c :=
    hδ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hCl, hCK]) (by positivity)) hL0)
  have hB' : |B1| ≤ C * q ^ 2 :=
    hB.trans (mul_le_mul_of_nonneg_right (by linarith only [hCl, hCK]) (by positivity))
  have hRexp : Real.exp (-(|v| ^ (3 / 2 : ℝ) / Cg)) ≤ G := hmono Cg hCg (le_max_left _ _)
  have hZ0 : 0 ≤ q ^ 2 * G + c ^ (-(3 / 2) : ℝ) := by positivity
  have hR' : |R| ≤ C * (q ^ 2 * G + c ^ (-(3 / 2) : ℝ)) := by
    refine hR.trans (hRem.trans ?_)
    have h1 : q ^ 2 * Real.exp (-(|v| ^ (3 / 2 : ℝ) / Cg)) ≤ q ^ 2 * G := mul_le_mul_of_nonneg_left hRexp (by positivity)
    have h2 : C₁ * (q ^ 2 * Real.exp (-(|v| ^ (3 / 2 : ℝ) / Cg)) + c ^ (-(3 / 2) : ℝ)) ≤
        C₁ * (q ^ 2 * G + c ^ (-(3 / 2) : ℝ)) := mul_le_mul_of_nonneg_left (by linarith only [h1]) (by linarith only [hC₁])
    exact h2.trans (mul_le_mul_of_nonneg_right (by linarith only [hCl, hCK]) hZ0)
  rw [← hqi] at hid'
  have key := etilde_bound_arith_lobe (C := C) (Cx := Cx) (q := q) (G := G) (Y := c ^ (-(3 / 2) : ℝ)) (L := Real.log c) (δ := δ)
    hC1 hCx hq0 hq1 hG0 hY0 hL hLq hδ' hP' hS' hB' hK' hI' hJ' hR' (by rw [abs_of_nonneg (by positivity)]; exact hOx) hid'
  rw [hq2, hqi] at key
  exact key

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.etilde_clause_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms etilde_clause_gt

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.etilde_clause_lobe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms etilde_clause_lobe

end

end FormalResearch.ModularBootstrap.FiveTerm
