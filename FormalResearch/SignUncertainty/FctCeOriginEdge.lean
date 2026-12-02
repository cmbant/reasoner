module

public import FormalResearch.SignUncertainty.FctCeOriginBump
public import FormalResearch.SignUncertainty.FctPhysicalBudget
public import FormalResearch.SignUncertainty.FctCeAssemblyAdmiss

/-!
# The bump edge terms `bump_B(1)` are negligible (component (E), origin matching, item (c))

For a family of bumps `B_c` obeying a `BumpProfile (3/2) δ_c M_c α β K` with `δ_c ≥ a₀ c^{-1/2}` and `M_c` bounded (uniformly in
`c`), the value `(bumpDW c (B c) 1).re` of the bump transform at the far endpoint is `O(c^{-N})` for every `N`
(`bumpDW_one_re_small`; from `bumpDW_one_re_abs_le`, `BumpProfile.l1_le` and the support `B = 0` below `3δ/2`).  This discharges the
edge terms `(bump_{-h} 1).re`, `(bump_ĥ 1).re` of the `d = 0` defect `ceWnegh_zero_defect`.  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-- A `BumpProfile` stays a `BumpProfile` when its near-exponent `α` is increased (`x ≤ 1` on the near range). -/
lemma BumpProfile.mono_alpha {b δ M α α' β : ℝ} {K : ℕ → ℝ} {B : ℝ → ℝ} (h : BumpProfile b δ M α β K B)
    (hb : 0 < b * δ) (hαα : α ≤ α') : BumpProfile b δ M α' β K B where
  smooth := h.smooth
  support := h.support
  near k x hx hx1 := by
    have hx0 : 0 < x := lt_of_lt_of_le hb hx
    refine (h.near k x hx hx1).trans ?_
    have hKM : 0 ≤ K k * M := by
      by_contra hneg
      have h1 := h.near k x hx hx1
      have h2 : 0 ≤ |iteratedDeriv k B x| := abs_nonneg _
      have h3 : 0 < x ^ (-α - (k : ℝ)) := Real.rpow_pos_of_pos hx0 _
      have := mul_neg_of_neg_of_pos (not_le.mp hneg) h3
      linarith
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)) hKM
  far := h.far

/-- **The edge value of a bump with a profile**: `|(bumpDW c B 1).re| ≤ c^{-1/3} e^{-3cδ/2} · K₀ M (∫_{3δ/2}^1 x^{-α} + 1/(β-1))`. -/
lemma bumpDW_one_re_le_profile {c δ M α β : ℝ} {K : ℕ → ℝ} {B : ℝ → ℝ} (hc : 0 < c) (hδ : 0 < δ) (hδ1 : 3 / 2 * δ ≤ 1)
    (hβ : 1 < β) (h : BumpProfile (3 / 2) δ M α β K B) :
    |(bumpDW c B 1).re| ≤ c ^ (-(1 / 3 : ℝ)) * (Real.exp (-(c * (3 / 2 * δ))) *
      (K 0 * M * ((∫ x in (3 / 2 * δ)..1, x ^ (-α)) + 1 / (β - 1)))) := by
  have hb : 0 < (3 / 2 : ℝ) * δ := by positivity
  have hint : Integrable B := by simpa using h.integrable_iteratedDeriv hδ1 hβ 0
  have h1 := bumpDW_one_re_abs_le (a := 3 / 2 * δ) hc B hint h.support
  have h2 := h.l1_le hb hδ1 hβ 0
  simp only [iteratedDeriv_zero, Nat.cast_zero, add_zero] at h2
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  simpa [Real.norm_eq_abs] using h2

/-- **The edge value of the bump family is `O(c^{-N})`** for every `N` (`δ_c ≥ a₀ c^{-1/2}`, `M_c ≤ M_u`, `α, β > 1`). -/
theorem bumpDW_one_re_small {B : ℝ → ℝ → ℝ} {δ M : ℝ → ℝ} {α β Mu a₀ c₁ : ℝ} {K : ℕ → ℝ}
    (hα : 1 < α) (hβ : 1 < β) (ha₀ : 0 < a₀)
    (hM : ∀ c : ℝ, c₁ ≤ c → 0 ≤ M c ∧ M c ≤ Mu)
    (hδ : ∀ c : ℝ, c₁ ≤ c → 0 < c ∧ a₀ * c ^ (-(1 / 2 : ℝ)) ≤ δ c ∧ 3 / 2 * δ c ≤ 1)
    (hprof : ∀ c : ℝ, c₁ ≤ c → BumpProfile (3 / 2) (δ c) (M c) α β K (B c)) (N : ℝ) :
    ∃ E c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c → |(bumpDW c (B c) 1).re| ≤ E * c ^ (-N) := by
  set κ : ℝ := 3 * a₀ / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  set X' : ℝ := (3 / 2 * a₀) ^ (1 - α) / (α - 1) with hX'
  set Y : ℝ := 1 / (β - 1) with hY
  have hX'0 : 0 ≤ X' := by
    have : 0 ≤ (3 / 2 * a₀) ^ (1 - α) := Real.rpow_nonneg (by positivity) _
    rw [hX']; exact div_nonneg this (by linarith)
  have hY0 : 0 ≤ Y := div_nonneg zero_le_one (by linarith)
  set q1 : ℝ := N - 1 / 3 + (α - 1) / 2 with hq1
  set q2 : ℝ := N - 1 / 3 with hq2
  have e1 := exp_absorb hκ0 q1 (η := 1) one_pos
  have e2 := exp_absorb hκ0 q2 (η := 1) one_pos
  obtain ⟨c₂, hc₂⟩ := (e1.and (e2.and (eventually_gt_atTop 0))).exists_forall_of_atTop
  refine ⟨|K 0| * Mu * (X' + Y), max c₁ c₂, fun c hc => ?_⟩
  have hc₁ : c₁ ≤ c := (le_max_left _ _).trans hc
  obtain ⟨hq1c, hq2c, hc0⟩ := hc₂ c ((le_max_right _ _).trans hc)
  obtain ⟨hM0, hMu⟩ := hM c hc₁
  obtain ⟨-, hδa, hδ1⟩ := hδ c hc₁
  have hδpos : 0 < δ c := lt_of_lt_of_le (by positivity) hδa
  have hmain := bumpDW_one_re_le_profile hc0 hδpos hδ1 hβ (hprof c hc₁)
  -- the integral
  have hb : 0 < (3 / 2 : ℝ) * δ c := by positivity
  have hI := (integral_rpow_neg_bounds (a := α) hb hδ1).1 hα
  have hI0 : 0 ≤ ∫ x in (3 / 2 * δ c)..1, x ^ (-α) :=
    intervalIntegral.integral_nonneg hδ1 (fun x hx => Real.rpow_nonneg (hb.le.trans hx.1) _)
  have hpw : (3 / 2 * δ c) ^ (1 - α) ≤ (3 / 2 * a₀) ^ (1 - α) * c ^ ((α - 1) / 2) := by
    have hle : 3 / 2 * (a₀ * c ^ (-(1 / 2 : ℝ))) ≤ 3 / 2 * δ c := by linarith
    have hpos : 0 < 3 / 2 * (a₀ * c ^ (-(1 / 2 : ℝ))) := by positivity
    have h5 := rpow_neg_le_of_le hpos hle (p := α - 1) (by linarith)
    have e : (3 / 2 * (a₀ * c ^ (-(1 / 2 : ℝ)))) ^ (-(α - 1)) = (3 / 2 * a₀) ^ (1 - α) * c ^ ((α - 1) / 2) := by
      rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc0.le]
      congr 2 <;> ring
    rw [e] at h5
    have e2 : (3 / 2 * δ c) ^ (-(α - 1)) = (3 / 2 * δ c) ^ (1 - α) := by congr 1; ring
    rwa [e2] at h5
  have hIX : (∫ x in (3 / 2 * δ c)..1, x ^ (-α)) ≤ X' * c ^ ((α - 1) / 2) := by
    refine hI.trans ?_
    have h6 := div_le_div_of_nonneg_right hpw (by linarith : (0 : ℝ) ≤ α - 1)
    refine h6.trans_eq ?_
    rw [hX']; ring
  have hexp : Real.exp (-(c * (3 / 2 * δ c))) ≤ Real.exp (-κ * Real.sqrt c) := by
    apply Real.exp_le_exp.mpr
    have h3 : c * (a₀ * c ^ (-(1 / 2 : ℝ))) = a₀ * Real.sqrt c := by
      rw [Real.sqrt_eq_rpow, mul_left_comm, ← Real.rpow_one_add' hc0.le (by norm_num)]; norm_num
    have : c * (a₀ * c ^ (-(1 / 2 : ℝ))) ≤ c * δ c := mul_le_mul_of_nonneg_left hδa hc0.le
    rw [hκ]; nlinarith
  have hKM : K 0 * M c ≤ |K 0| * Mu :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) hM0).trans (mul_le_mul_of_nonneg_left hMu (abs_nonneg _))
  have hKM0 : 0 ≤ |K 0| * Mu := mul_nonneg (abs_nonneg _) (hM0.trans hMu)
  have hIY : (∫ x in (3 / 2 * δ c)..1, x ^ (-α)) + Y ≤ X' * c ^ ((α - 1) / 2) + Y := by linarith
  have hP : K 0 * M c * ((∫ x in (3 / 2 * δ c)..1, x ^ (-α)) + 1 / (β - 1)) ≤
      |K 0| * Mu * (X' * c ^ ((α - 1) / 2) + Y) :=
    mul_le_mul hKM hIY (by rw [← hY]; linarith) hKM0
  have ec1 : c ^ (-(1 / 3 : ℝ)) * c ^ ((α - 1) / 2) = c ^ (-N) * c ^ q1 := by
    rw [← Real.rpow_add hc0, ← Real.rpow_add hc0]; congr 1; rw [hq1]; ring
  have ec2 : c ^ (-(1 / 3 : ℝ)) = c ^ (-N) * c ^ q2 := by
    rw [← Real.rpow_add hc0]; congr 1; rw [hq2]; ring
  have hcN : 0 ≤ c ^ (-N) := (Real.rpow_pos_of_pos hc0 _).le
  have hex0 := (Real.exp_pos (-κ * Real.sqrt c)).le
  calc |(bumpDW c (B c) 1).re|
      ≤ c ^ (-(1 / 3 : ℝ)) * (Real.exp (-(c * (3 / 2 * δ c))) *
          (K 0 * M c * ((∫ x in (3 / 2 * δ c)..1, x ^ (-α)) + 1 / (β - 1)))) := hmain
    _ ≤ c ^ (-(1 / 3 : ℝ)) * (Real.exp (-κ * Real.sqrt c) * (|K 0| * Mu * (X' * c ^ ((α - 1) / 2) + Y))) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hc0 _).le
        have hP'0 : 0 ≤ |K 0| * Mu * (X' * c ^ ((α - 1) / 2) + Y) :=
          mul_nonneg hKM0 (add_nonneg (mul_nonneg hX'0 (Real.rpow_nonneg hc0.le _)) hY0)
        exact (mul_le_mul_of_nonneg_left hP (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_right hexp hP'0)
    _ = |K 0| * Mu * (X' * ((c ^ (-N)) * (c ^ q1 * Real.exp (-κ * Real.sqrt c))) +
          Y * ((c ^ (-N)) * (c ^ q2 * Real.exp (-κ * Real.sqrt c)))) := by
        have e3 : c ^ (-(1 / 3 : ℝ)) * c ^ ((α - 1) / 2) * Real.exp (-κ * Real.sqrt c) =
            c ^ (-N) * (c ^ q1 * Real.exp (-κ * Real.sqrt c)) := by rw [ec1]; ring
        have e4 : c ^ (-(1 / 3 : ℝ)) * Real.exp (-κ * Real.sqrt c) =
            c ^ (-N) * (c ^ q2 * Real.exp (-κ * Real.sqrt c)) := by rw [ec2]; ring
        calc _ = |K 0| * Mu * (X' * (c ^ (-(1 / 3 : ℝ)) * c ^ ((α - 1) / 2) * Real.exp (-κ * Real.sqrt c)) +
              Y * (c ^ (-(1 / 3 : ℝ)) * Real.exp (-κ * Real.sqrt c))) := by ring
          _ = _ := by rw [e3, e4]
    _ ≤ |K 0| * Mu * (X' * (c ^ (-N) * 1) + Y * (c ^ (-N) * 1)) := by
        gcongr
    _ = _ := by ring

/-- **The edge values of the two Cohn--Elkies bumps are negligible** (`fct:ce-band`, origin matching; proved): for fixed
`K₁ ≥ 0`, `K₃` and every `N`, `|(bump_{-h} 1).re|, |(bump_ĥ 1).re| ≤ E c^{-N}` for large `c`
(`bump = bumpDW c B`, `B_{-h} = cePhysBump`, `B_ĥ = ceHhatBump`). -/
theorem ceBump_edges_small {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4)
    {K1 : ℝ} (hK1 : 0 ≤ K1) (K3 N : ℝ) :
    ∃ E c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c →
      |(bumpDW c (cePhysBump χ h c K1) 1).re| ≤ E * c ^ (-N) ∧
      |(bumpDW c (ceHhatBump χ h K1 K3 c) 1).re| ≤ E * c ^ (-N) := by
  have hwz := fctWarpZeroK_of_solve .ce h
  have hD := fctDescent_uncondK .ce hK4 h
  have hnf := fctNinvK_half_two .ce hD
  obtain ⟨c_d, a₀, _, _, _, _, _, M_B0, M_BK, _, _, _, _, K_B, hcd2, ha₀, _, _, _, _, _,
    hMB0, hMBK, _, hdec⟩ := physBump_decompK .ce hχ hK4 (fctNinvK .ce h) hwz hnf
  have hε : kindEps .ce (-1 : ℝ) := by simp [kindEps]
  have hsc : ∀ c : ℝ, c_d ≤ c → a₀ * c ^ (-(1 / 2 : ℝ)) ≤ physDelta c ∧ 0 < physDelta c ∧
      3 / 2 * physDelta c ≤ 1 ∧ a₀ ≤ Real.sqrt c * physDelta c := fun c hc => by
    obtain ⟨h1, -, h3, h4, -, h6, -⟩ := (hdec K1 (-1) c hK1 hε hc).1
    exact ⟨h1, h4, h6, h3⟩
  have hc0 : ∀ c : ℝ, c_d ≤ c → 0 < c := fun c hc => by
    linarith
  -- the physical bump
  have hM : ∀ c : ℝ, max c_d 1 ≤ c → 0 ≤ M_B0 + M_BK * K1 * c⁻¹ ∧ M_B0 + M_BK * K1 * c⁻¹ ≤ M_B0 + M_BK * K1 := by
    intro c hc
    have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
    have hci : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
    have hp : 0 ≤ M_BK * K1 := mul_nonneg hMBK hK1
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hci hp]
  obtain ⟨E1, c1, hE1⟩ := bumpDW_one_re_small (B := fun c => cePhysBump χ h c K1) (δ := physDelta)
    (M := fun c => M_B0 + M_BK * K1 * c⁻¹) (α := 7 / 2) (β := 3 / 2) (Mu := M_B0 + M_BK * K1) (a₀ := a₀)
    (c₁ := max c_d 1) (K := K_B) (by norm_num) (by norm_num) ha₀ hM
    (fun c hc => ⟨by linarith [le_max_right c_d 1], (hsc c ((le_max_left _ _).trans hc)).1,
      (hsc c ((le_max_left _ _).trans hc)).2.2.1⟩)
    (fun c hc => (hdec K1 (-1) c hK1 hε ((le_max_left _ _).trans hc)).2.2.2.2.2.2.2.2) N
  -- the reflected bump
  obtain ⟨M_hat, α_hat, β_hat, c_b, K_hat, hMh, hβh, hcb, hprof⟩ := ceHhatBump_reflBumpProfileHyp hχ hK4 h K1 K3
  obtain ⟨E2, c2, hE2⟩ := bumpDW_one_re_small (B := fun c => ceHhatBump χ h K1 K3 c) (δ := physDelta)
    (M := fun _ => M_hat) (α := max α_hat 2) (β := β_hat) (Mu := M_hat) (a₀ := a₀)
    (c₁ := max c_d c_b) (K := K_hat) (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) (by linarith) ha₀
    (fun _ _ => ⟨hMh, le_rfl⟩)
    (fun c hc => ⟨by linarith [le_max_left c_d c_b, hcb, hc0 c ((le_max_left _ _).trans hc)],
      (hsc c ((le_max_left _ _).trans hc)).1, (hsc c ((le_max_left _ _).trans hc)).2.2.1⟩)
    (fun c hc => (hprof ((le_max_right _ _).trans hc)).mono_alpha
      (by have := (hsc c ((le_max_left _ _).trans hc)).2.1; positivity) (le_max_left _ _)) N
  refine ⟨max E1 E2, max (max c1 c2) c_d, fun c hc => ?_⟩
  have hcd : c_d ≤ c := (le_max_right _ _).trans hc
  have hc12 : max c1 c2 ≤ c := (le_max_left _ _).trans hc
  have hcN : 0 ≤ c ^ (-N) := (Real.rpow_pos_of_pos (hc0 c hcd) _).le
  exact ⟨(hE1 c ((le_max_left _ _).trans hc12)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hcN),
    (hE2 c ((le_max_right _ _).trans hc12)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hcN)⟩

/-- info: 'FormalResearch.SignUncertainty.bumpDW_one_re_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bumpDW_one_re_small

/-- info: 'FormalResearch.SignUncertainty.ceBump_edges_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ceBump_edges_small

end FormalResearch.SignUncertainty
