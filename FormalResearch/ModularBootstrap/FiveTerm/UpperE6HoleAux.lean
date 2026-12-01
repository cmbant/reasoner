module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Weight
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Gf

/-!
# FIVE-U package E6, step S8 (D3): auxiliary bounds for the hole instantiation

* `etaSharp_le`: `η♯ ≤ 2` on `x > ξ_*` for `c` large (`cosh(2π η_II) - 1 = R_δ F_v ≤ √2 (1 + κ)`, `κ = C_buf c⁻¹ log c ≤ 1`);
* `div_log_ge`: `√c / 2 ≤ c / log c`; `log_le_two_sqrt`;
* `floor_inv_le`: `1/⌊y⌋ ≤ 2/y` for `y ≥ 1`; `log_div_anti`: `(1 + log n)/n` is decreasing on `[e, ∞)`.

Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open UpperDesign UpperE1 OuterStrip FormalResearch.ModularBootstrap.Upper.Comb

lemma log_le_two_sqrt {c : ℝ} (hc : 0 < c) : Real.log c ≤ 2 * Real.sqrt c := by
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have h := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hc.le] at h
  linarith

lemma div_log_ge {c : ℝ} (hc : 1 < c) : Real.sqrt c / 2 ≤ c / Real.log c := by
  have hl : 0 < Real.log c := Real.log_pos hc
  have hs := log_le_two_sqrt (by linarith : 0 < c)
  have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt (by linarith)
  have hs0 : 0 < Real.sqrt c := Real.sqrt_pos.mpr (by linarith)
  rw [le_div_iff₀ hl]
  nlinarith only [hs, hsq, hs0]

lemma div_log_ge_of {c T : ℝ} (hT : 0 ≤ T) (hc : 4 * T ^ 2 + 2 ≤ c) : T ≤ c / Real.log c := by
  have hc1 : 1 < c := by nlinarith only [hc, sq_nonneg T]
  refine le_trans ?_ (div_log_ge hc1)
  have : 2 * T ≤ Real.sqrt c := by
    rw [show 2 * T = Real.sqrt ((2 * T) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith only [hc])
  linarith

lemma floor_inv_le {y : ℝ} (hy : 1 ≤ y) : 1 / (⌊y⌋₊ : ℝ) ≤ 2 / y := by
  have h1 : (1 : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using hy)
  have h2 : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

lemma log_div_anti {m n : ℝ} (hm : Real.exp 1 ≤ m) (hmn : m ≤ n) : (1 + Real.log n) / n ≤ (1 + Real.log m) / m := by
  have hm0 : 0 < m := lt_of_lt_of_le (Real.exp_pos 1) hm
  have hn0 : 0 < n := by linarith
  have h1 := Real.log_div_self_antitoneOn (show m ∈ Ici (Real.exp 1) from hm)
    (show n ∈ Ici (Real.exp 1) from le_trans hm hmn) hmn
  have h2 : 1 / n ≤ 1 / m := one_div_le_one_div_of_le hm0 hmn
  have e : ∀ t : ℝ, (1 + Real.log t) / t = 1 / t + Real.log t / t := fun t => by ring
  rw [e, e]
  simpa using add_le_add h2 h1

theorem etaSharp_le (P : UpperParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar < x →
    0 ≤ Real.arcosh (1 + coshm1II P c x) / (2 * π) ∧ Real.arcosh (1 + coshm1II P c x) / (2 * π) ≤ 2 := by
  obtain ⟨cA, hcA⟩ := Acoef_le_one
  have hCb := P.one_le_Cbuf
  refine ⟨max (max cA (4 * P.Cbuf ^ 2 + 2)) (max ((16 * P.Kδ) ^ 2 + 1) 2), ?_, fun c hc x hx => ?_⟩
  · exact le_trans (by norm_num) (le_max_right _ _)
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcA', hcC⟩, hcK, hc2⟩ := hc
  have hc1 : 1 < c := by linarith
  have hc0 : 0 < c := by linarith
  have hδ1 := delta_lt_quarter P.toCutoffParams hcK
  have hδ0 := delta_pos P.toCutoffParams hc1
  obtain ⟨hR0, hR2, -⟩ := UpperE1.Rdel_facts hx hδ0 hδ1.le
  have hv0 := vx_pos hx
  have hv1 : vx x ≤ 1 := (vx_lt_one _).le
  have hA0 := Acoef_nonneg c hc0
  have hPsi := Psi_ge_one hA0 hv0 hv1
  have hκ : kappaB P c ≤ 1 := by
    unfold kappaB
    have hl := log_le_two_sqrt hc0
    have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc0.le
    have hs0 : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
    have h2 : 2 * P.Cbuf ≤ Real.sqrt c := by
      rw [show 2 * P.Cbuf = Real.sqrt ((2 * P.Cbuf) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
      exact Real.sqrt_le_sqrt (by nlinarith only [hcC])
    rw [Real.rpow_neg_one, mul_assoc, mul_comm c⁻¹, ← mul_assoc, ← div_eq_mul_inv, div_le_one hc0]
    nlinarith only [hl, h2, hsq, hs0, hCb, Real.log_pos hc1]
  have hκ0 : 0 ≤ kappaB P c := by
    unfold kappaB
    have : 0 ≤ Real.log c := (Real.log_pos hc1).le
    have : 0 < c ^ (-1 : ℝ) := Real.rpow_pos_of_pos hc0 _
    positivity
  have hF : Fv (Acoef c) (kappaB P c) (vx x) ≤ 2 := by
    unfold Fv
    have : (Psi (Acoef c) (vx x))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hPsi
    linarith
  have hF0 : 0 ≤ Fv (Acoef c) (kappaB P c) (vx x) := by
    unfold Fv
    have : 0 < (Psi (Acoef c) (vx x))⁻¹ := inv_pos.mpr (lt_of_lt_of_le one_pos hPsi)
    linarith
  have hch : coshm1II P c x ≤ 3 := by
    rw [coshm1II_eq P hx]
    have : Rdel (delta P.toCutoffParams c) x * Fv (Acoef c) (kappaB P c) (vx x) ≤ √2 * 2 :=
      mul_le_mul hR2 hF hF0 (Real.sqrt_nonneg _)
    have h2 : √2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hch0 : 0 ≤ coshm1II P c x := by
    rw [coshm1II_eq P hx]; exact mul_nonneg hR0.le hF0
  have hy : 1 ≤ 1 + coshm1II P c x := by linarith
  have hs0 := Real.arcosh_nonneg hy
  refine ⟨by positivity, ?_⟩
  set s := Real.arcosh (1 + coshm1II P c x) with hs
  have hcosh : Real.cosh s = 1 + coshm1II P c x := Real.cosh_arcosh hy
  have hexp : s + 1 ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have hcs : Real.exp s ≤ 2 * Real.cosh s := by
    rw [Real.cosh_eq]; have := Real.exp_pos (-s); linarith
  have hs7 : s ≤ 7 := by linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hs7, Real.pi_gt_three]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.etaSharp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms etaSharp_le

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
