module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5T1
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Site

/-!
# FIVE-U package E8, part 47: relative comparison of the taper curve with the Airy curve (step C5.3, 1b)

`t1_rel_airy`: with the displacement bound `|a_k - u_k| ≤ C_δ Λ k^{-2/3}` (`k ≥ 2`, `site_data3` clause 1), the derivative of
the width-weight curve `t` satisfies `|t'(n) - κ s_Ai'(n)| ≤ (24 C_δ/κ · Λ n^{-1/3} + 2 C₀ e^{C₀} n^{-2}) κ s_Ai'(n)`
(`airySite1_lower`: `κ s_Ai'(n) ≥ κ n^{-1/3}/8`).  `t1_sq_le`: then `t'(k)² ≤ 4 e^{2C₀} (κ s_Ai'(n))²` for `|k - n| ≤ n/2` as soon
as the relative error is `≤ 1`.  Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.Special

lemma rpow_neg23_le {n : ℝ} (hn : 2 ≤ n) :
    (n - 1) ^ (-(2 / 3) : ℝ) ≤ 2 * n ^ (-(2 / 3) : ℝ) := by
  have hn0 : 0 < n := by linarith
  have h1 : (n - 1) ^ (-(2 / 3) : ℝ) ≤ (n / 2) ^ (-(2 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
  have h2 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(2 / 3) : ℝ) := by
    calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; norm_num
      _ ≤ (2 : ℝ) ^ (-(2 / 3) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h3 : (n / 2) ^ (-(2 / 3) : ℝ) = n ^ (-(2 / 3) : ℝ) / (2 : ℝ) ^ (-(2 / 3) : ℝ) :=
    Real.div_rpow hn0.le (by norm_num) _
  have h4 : 0 < n ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hn0 _
  have h5 : n ^ (-(2 / 3) : ℝ) / (2 : ℝ) ^ (-(2 / 3) : ℝ) ≤ 2 * n ^ (-(2 / 3) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [h2, h4]
  rw [h3] at h1
  exact h1.trans h5

theorem t1_rel_airyOf (D : OuterStrip.OuterTipDatum) {t t1 t2 t3 : ℝ → ℝ} {C0 : ℝ} (hC0 : 400000 ≤ C0)
    (ht : ScaleHyp t t1 t2 t3 C0) (P0 : CutoffParams) (c : ℝ)
    (hnode : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P0 c → t k = -uSiteOf D P0 c k) {Cd Λ : ℝ}
    (hdisp : ∀ k : ℕ, 2 ≤ k → |airyZero k - uSiteOf D P0 c k| ≤ Cd * Λ * (k : ℝ) ^ (-(2 / 3) : ℝ))
    {n : ℕ} (hn3 : 3 ≤ n) (hn : n + 1 ≤ 2 * Nsplit P0 c) (hA : 8 / 3 * C0 * Real.exp C0 ≤ (n : ℝ) ^ 2) :
    |t1 n - kappaComb * airySite1 n| ≤
      (24 * Cd / kappaComb * Λ * (n : ℝ) ^ (-(1 / 3) : ℝ) + 2 * C0 * Real.exp C0 / (n : ℝ) ^ 2) *
        (kappaComb * airySite1 n) := by
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have h0 := t1_cmp_airyOf D hC0 ht P0 c hnode hn3 hn hA
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hd1 := hdisp (n + 1) (by omega)
  have hd2 := hdisp (n - 1) (by omega)
  have hc1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hc2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [hc1] at hd1
  rw [hc2] at hd2
  have hp1 : ((n : ℝ) + 1) ^ (-(2 / 3) : ℝ) ≤ (n : ℝ) ^ (-(2 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hn0 (by linarith) (by norm_num)
  have hp2 := rpow_neg23_le hn2
  have hs := airySite1_lower (t := (n : ℝ)) (by linarith)
  have hq : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hsq : (n : ℝ) ^ (-(2 / 3) : ℝ) = (n : ℝ) ^ (-(1 / 3) : ℝ) * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_add hn0]; norm_num
  have hnn : 0 ≤ Cd * Λ := by
    have h2 := hdisp 2 le_rfl
    have h3 : 0 < ((2 : ℕ) : ℝ) ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have h4 := abs_nonneg (airyZero 2 - uSiteOf D P0 c 2)
    by_contra hneg
    push Not at hneg
    nlinarith only [h2, h3, h4, hneg, mul_neg_of_neg_of_pos hneg h3]
  have hD : |airyZero (n + 1) - uSiteOf D P0 c (n + 1)| + |airyZero (n - 1) - uSiteOf D P0 c (n - 1)| ≤
      24 * Cd / kappaComb * Λ * (n : ℝ) ^ (-(1 / 3) : ℝ) * (kappaComb * airySite1 n) := by
    have e : 24 * Cd / kappaComb * Λ * (n : ℝ) ^ (-(1 / 3) : ℝ) * (kappaComb * airySite1 n) =
        24 * (Cd * Λ) * (n : ℝ) ^ (-(1 / 3) : ℝ) * airySite1 n := by
      field_simp
    rw [e]
    have h5 : Cd * Λ * (n : ℝ) ^ (-(2 / 3) : ℝ) ≥ 0 := mul_nonneg hnn (Real.rpow_nonneg hn0.le _)
    have h6 : (n : ℝ) ^ (-(1 / 3) : ℝ) * (n : ℝ) ^ (-(1 / 3) : ℝ) ≤
        (n : ℝ) ^ (-(1 / 3) : ℝ) * (8 * airySite1 n) :=
      mul_le_mul_of_nonneg_left (by linarith only [hs]) hq.le
    have h7 : Cd * Λ * ((n : ℝ) ^ (-(1 / 3) : ℝ) * (n : ℝ) ^ (-(1 / 3) : ℝ)) ≤
        Cd * Λ * ((n : ℝ) ^ (-(1 / 3) : ℝ) * (8 * airySite1 n)) := mul_le_mul_of_nonneg_left h6 hnn
    have h9 : Cd * Λ * (n : ℝ) ^ (-(2 / 3) : ℝ) =
        Cd * Λ * ((n : ℝ) ^ (-(1 / 3) : ℝ) * (n : ℝ) ^ (-(1 / 3) : ℝ)) := by rw [hsq]
    have h10 := mul_le_mul_of_nonneg_left hp1 hnn
    have h11 := mul_le_mul_of_nonneg_left hp2 hnn
    have h12 : Cd * Λ * (2 * (n : ℝ) ^ (-(2 / 3) : ℝ)) = 2 * (Cd * Λ * (n : ℝ) ^ (-(2 / 3) : ℝ)) := by ring
    have h13 : 24 * (Cd * Λ) * (n : ℝ) ^ (-(1 / 3) : ℝ) * airySite1 n =
        3 * (Cd * Λ * ((n : ℝ) ^ (-(1 / 3) : ℝ) * (8 * airySite1 n))) := by ring
    linarith only [hd1, hd2, h7, h9, h10, h11, h12, h13]
  calc |t1 n - kappaComb * airySite1 n| ≤ _ := h0
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add hD le_rfl

theorem t1_rel_airy {t t1 t2 t3 : ℝ → ℝ} {C0 : ℝ} (hC0 : 400000 ≤ C0) (ht : ScaleHyp t t1 t2 t3 C0)
    (P0 : CutoffParams) (c : ℝ)
    (hnode : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P0 c → t k = -uSite P0 c k) {Cd Λ : ℝ}
    (hdisp : ∀ k : ℕ, 2 ≤ k → |airyZero k - uSite P0 c k| ≤ Cd * Λ * (k : ℝ) ^ (-(2 / 3) : ℝ))
    {n : ℕ} (hn3 : 3 ≤ n) (hn : n + 1 ≤ 2 * Nsplit P0 c) (hA : 8 / 3 * C0 * Real.exp C0 ≤ (n : ℝ) ^ 2) :
    |t1 n - kappaComb * airySite1 n| ≤
      (24 * Cd / kappaComb * Λ * (n : ℝ) ^ (-(1 / 3) : ℝ) + 2 * C0 * Real.exp C0 / (n : ℝ) ^ 2) *
        (kappaComb * airySite1 n) := by
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have h0 := t1_cmp_airy hC0 ht P0 c hnode hn3 hn hA
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hd1 := hdisp (n + 1) (by omega)
  have hd2 := hdisp (n - 1) (by omega)
  have hc1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hc2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [hc1] at hd1
  rw [hc2] at hd2
  have hp1 : ((n : ℝ) + 1) ^ (-(2 / 3) : ℝ) ≤ (n : ℝ) ^ (-(2 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hn0 (by linarith) (by norm_num)
  have hp2 := rpow_neg23_le hn2
  have hs := airySite1_lower (t := (n : ℝ)) (by linarith)
  have hq : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hsq : (n : ℝ) ^ (-(2 / 3) : ℝ) = (n : ℝ) ^ (-(1 / 3) : ℝ) * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_add hn0]; norm_num
  have hnn : 0 ≤ Cd * Λ := by
    have h2 := hdisp 2 le_rfl
    have h3 : 0 < ((2 : ℕ) : ℝ) ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have h4 := abs_nonneg (airyZero 2 - uSite P0 c 2)
    by_contra hneg
    push Not at hneg
    nlinarith only [h2, h3, h4, hneg, mul_neg_of_neg_of_pos hneg h3]
  have hD : |airyZero (n + 1) - uSite P0 c (n + 1)| + |airyZero (n - 1) - uSite P0 c (n - 1)| ≤
      24 * Cd / kappaComb * Λ * (n : ℝ) ^ (-(1 / 3) : ℝ) * (kappaComb * airySite1 n) := by
    have e : 24 * Cd / kappaComb * Λ * (n : ℝ) ^ (-(1 / 3) : ℝ) * (kappaComb * airySite1 n) =
        24 * (Cd * Λ) * (n : ℝ) ^ (-(1 / 3) : ℝ) * airySite1 n := by
      field_simp
    rw [e]
    have h5 : Cd * Λ * (n : ℝ) ^ (-(2 / 3) : ℝ) ≥ 0 := mul_nonneg hnn (Real.rpow_nonneg hn0.le _)
    have h6 : (n : ℝ) ^ (-(1 / 3) : ℝ) * (n : ℝ) ^ (-(1 / 3) : ℝ) ≤
        (n : ℝ) ^ (-(1 / 3) : ℝ) * (8 * airySite1 n) :=
      mul_le_mul_of_nonneg_left (by linarith only [hs]) hq.le
    have h7 : Cd * Λ * ((n : ℝ) ^ (-(1 / 3) : ℝ) * (n : ℝ) ^ (-(1 / 3) : ℝ)) ≤
        Cd * Λ * ((n : ℝ) ^ (-(1 / 3) : ℝ) * (8 * airySite1 n)) := mul_le_mul_of_nonneg_left h6 hnn
    have h9 : Cd * Λ * (n : ℝ) ^ (-(2 / 3) : ℝ) =
        Cd * Λ * ((n : ℝ) ^ (-(1 / 3) : ℝ) * (n : ℝ) ^ (-(1 / 3) : ℝ)) := by rw [hsq]
    have h10 := mul_le_mul_of_nonneg_left hp1 hnn
    have h11 := mul_le_mul_of_nonneg_left hp2 hnn
    have h12 : Cd * Λ * (2 * (n : ℝ) ^ (-(2 / 3) : ℝ)) = 2 * (Cd * Λ * (n : ℝ) ^ (-(2 / 3) : ℝ)) := by ring
    have h13 : 24 * (Cd * Λ) * (n : ℝ) ^ (-(1 / 3) : ℝ) * airySite1 n =
        3 * (Cd * Λ * ((n : ℝ) ^ (-(1 / 3) : ℝ) * (8 * airySite1 n))) := by ring
    linarith only [hd1, hd2, h7, h9, h10, h11, h12, h13]
  calc |t1 n - kappaComb * airySite1 n| ≤ _ := h0
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add hD le_rfl

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.t1_rel_airy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms t1_rel_airy

/-- Neighbouring taper derivatives are bounded by the Airy derivative at the node: if
`|t'(n) - s'| ≤ ρ s'` with `ρ ≤ 1` (`s' > 0`), then `t'(k)² ≤ 4 e^{2C₀} s'²` for `|k - n| ≤ n/2`. -/
lemma t1_sq_le {t t1 t2 t3 : ℝ → ℝ} {C0 n k σ ρ : ℝ} (ht : ScaleHyp t t1 t2 t3 C0) (hn : 2 ≤ n)
    (hk : |k - n| ≤ n / 2) (hσ : 0 < σ) (hρ : ρ ≤ 1) (h : |t1 n - σ| ≤ ρ * σ) :
    t1 k ^ 2 ≤ 4 * Real.exp (2 * C0) * σ ^ 2 := by
  have hr := (ht.s1_ratio hn hk).2
  have hp := ht.pos n (by linarith)
  have hpk := ht.pos k (by
    have := abs_le.mp hk
    linarith [this.1])
  have h1 : t1 n ≤ 2 * σ := by
    have := (abs_le.mp h).2
    nlinarith only [this, hρ, hσ]
  have h2 : t1 k ≤ Real.exp C0 * (2 * σ) :=
    hr.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
  have h3 : (t1 k) ^ 2 ≤ (Real.exp C0 * (2 * σ)) ^ 2 := pow_le_pow_left₀ hpk.le h2 2
  calc t1 k ^ 2 ≤ (Real.exp C0 * (2 * σ)) ^ 2 := h3
    _ = 4 * Real.exp (2 * C0) * σ ^ 2 := by
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
