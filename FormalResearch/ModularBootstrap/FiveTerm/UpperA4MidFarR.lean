module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidSmall
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidEta

/-!
# FIVE-U assembly A4, far Mid cells: the `ρ`-bridge scalars and the `E7` size

`rho_scalar` (`η = C_Ψ/(c λ σ̂) ≤ K_η c^{-1/3} n^{-2/3}`, `e_1 = |a_1| δ/(|a_n|(v - |a_1|)) ≤ |a_1| δ n^{-2/3}`, `e_2 = |d|/(v - |a_1|) ≤ 3 D c^{-1}`,
all `≤ 1/2` for `n ≥ n_min`, `c ≥ c_0`), `e7_n` (`(1 + |σ̂|)^{-1/2} ≤ κ^{1/2} n^{-1/3}` from `κσ̂ ≥ n^{2/3}`).
Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarR

open UpperA4MidSmall UpperA4MidEta UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.Upper.Ramped

theorem rho_scalar (CΨ κ Kl a1 : ℝ) (hCΨ : 0 < CΨ) (hκ : 0 < κ) (hKl : 0 < Kl) (ha1 : 0 < a1) :
    ∃ nmin : ℝ, 1 ≤ nmin ∧ ∀ D : ℝ, 0 < D → ∃ c0 : ℝ, 3 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → ∀ nr : ℝ, nmin ≤ nr → ∀ v an d δ σ l : ℝ,
      l = Kl * c ^ (-(2 / 3) : ℝ) → κ * σ = v → nr ^ (2 / 3 : ℝ) ≤ v → 5 / 2 * nr ^ (2 / 3 : ℝ) ≤ an →
      a1 + 1 ≤ v → |v - an| = δ → δ ≤ 1 → |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c →
      CΨ / (c * l * σ) ≤ (CΨ * κ / Kl) * (c ^ (-(1 / 3) : ℝ) * nr ^ (-(2 / 3) : ℝ)) ∧ CΨ / (c * l * σ) ≤ 1 / 2 ∧
      a1 * |v - an| / (an * (v - a1)) ≤ a1 * (δ * nr ^ (-(2 / 3) : ℝ)) ∧ a1 * |v - an| / (an * (v - a1)) ≤ 1 / 2 ∧
      |d| / (v - a1) ≤ 3 * D * c ^ (-1 : ℝ) ∧ |d| / (v - a1) ≤ 1 / 2 := by
  obtain ⟨cn, hcn, hn⟩ := UpperE1.exists_rpow_neg_le (p := 2 / 3) (ε := 1 / (2 * (a1 + 1))) (by norm_num) (by positivity)
  refine ⟨max cn 1, le_max_right _ _, fun D hD => ?_⟩
  obtain ⟨c1, hc1, ht⟩ := t_small (ε := 1 / (2 * (CΨ * κ / Kl + 3 * D + 1))) (by positivity)
  refine ⟨max c1 3, le_max_right _ _, fun c hc nr hnr v an d δ σ l hl hσ hv han hva hδd hδ1 hd => ?_⟩
  have hc3 : 3 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hc1' : 1 ≤ c := by linarith
  have hnr1 : 1 ≤ nr := (le_max_right _ _).trans hnr
  have hnr0 : 0 < nr := by linarith
  have hm := hn nr ((le_max_left _ _).trans hnr)
  have hm0 : 0 ≤ nr ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hnr0.le _
  have hp : 0 < nr ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hnr0 _
  have hpm : nr ^ (2 / 3 : ℝ) * nr ^ (-(2 / 3) : ℝ) = 1 := by rw [← Real.rpow_add hnr0]; norm_num
  have htc := ht c ((le_max_left _ _).trans hc)
  have ht0 : 0 ≤ c ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
  have hδ0 : 0 ≤ δ := by rw [← hδd]; exact abs_nonneg _
  have hv0 : 0 < v := by linarith [Real.one_le_rpow hnr1 (by norm_num : (0:ℝ) ≤ 2 / 3)]
  have hσ0 : 0 < σ := by
    have : 0 < κ * σ := by rw [hσ]; exact hv0
    exact pos_of_mul_pos_right this hκ.le
  have han0 : 0 < an := by linarith
  have hva' : 0 < v - a1 := by linarith
  -- η
  have hcl : c * l = Kl * c ^ (1 / 3 : ℝ) := by
    rw [hl]
    have : c * c ^ (-(2 / 3) : ℝ) = c ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_one_add' hc0.le (by norm_num)]; norm_num
    rw [← this]; ring
  have hc13 : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hct : c ^ (1 / 3 : ℝ) * c ^ (-(1 / 3) : ℝ) = 1 := by rw [← Real.rpow_add hc0]; norm_num
  have hσlow : nr ^ (2 / 3 : ℝ) ≤ κ * σ := by rw [hσ]; exact hv
  have hηle : CΨ / (c * l * σ) ≤ (CΨ * κ / Kl) * (c ^ (-(1 / 3) : ℝ) * nr ^ (-(2 / 3) : ℝ)) := by
    rw [hcl, div_le_iff₀ (by positivity)]
    have h1 : (CΨ * κ / Kl) * (c ^ (-(1 / 3) : ℝ) * nr ^ (-(2 / 3) : ℝ)) * (Kl * c ^ (1 / 3 : ℝ) * σ) =
        CΨ * κ * σ * (c ^ (1 / 3 : ℝ) * c ^ (-(1 / 3) : ℝ)) * nr ^ (-(2 / 3) : ℝ) := by field_simp
    rw [h1, hct, mul_one]
    have h2 : CΨ * (κ * σ) * nr ^ (-(2 / 3) : ℝ) ≥ CΨ * nr ^ (2 / 3 : ℝ) * nr ^ (-(2 / 3) : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσlow hCΨ.le) hm0
    have h2' : CΨ * nr ^ (2 / 3 : ℝ) * nr ^ (-(2 / 3) : ℝ) = CΨ := by rw [mul_assoc, hpm, mul_one]
    nlinarith only [h2, h2']
  have hκc : (CΨ * κ / Kl) * (c ^ (-(1 / 3) : ℝ) * nr ^ (-(2 / 3) : ℝ)) ≤ 1 / 2 := by
    have hnr1' : nr ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hnr1 (by norm_num)
    have h1 : c ^ (-(1 / 3) : ℝ) * nr ^ (-(2 / 3) : ℝ) ≤ c ^ (-(1 / 3) : ℝ) := by
      nlinarith only [mul_le_mul_of_nonneg_left hnr1' ht0]
    have h2 : (CΨ * κ / Kl) * (c ^ (-(1 / 3) : ℝ) * nr ^ (-(2 / 3) : ℝ)) ≤ (CΨ * κ / Kl) * c ^ (-(1 / 3) : ℝ) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (CΨ * κ / Kl + 3 * D + 1) * c ^ (-(1 / 3) : ℝ) ≤ 1 / 2 := by
      calc (CΨ * κ / Kl + 3 * D + 1) * c ^ (-(1 / 3) : ℝ) ≤ (CΨ * κ / Kl + 3 * D + 1) * (1 / (2 * (CΨ * κ / Kl + 3 * D + 1))) :=
            mul_le_mul_of_nonneg_left htc (by positivity)
        _ = 1 / 2 := by field_simp
    have h4 : (CΨ * κ / Kl) * c ^ (-(1 / 3) : ℝ) ≤ (CΨ * κ / Kl + 3 * D + 1) * c ^ (-(1 / 3) : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) ht0
    linarith only [h2, h3, h4]
  -- e1
  have he1 : a1 * |v - an| / (an * (v - a1)) ≤ a1 * (δ * nr ^ (-(2 / 3) : ℝ)) := by
    rw [hδd, div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ an * (v - a1) * nr ^ (-(2 / 3) : ℝ) := by
      have h2 : 5 / 2 * nr ^ (2 / 3 : ℝ) * 1 ≤ an * (v - a1) := mul_le_mul han (by linarith) (by norm_num) han0.le
      have := mul_le_mul_of_nonneg_right h2 hm0
      nlinarith only [this, hpm]
    nlinarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg ha1.le hδ0)]
  have hmm : a1 * nr ^ (-(2 / 3) : ℝ) ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hm ha1.le
    have h3 : a1 * (1 / (2 * (a1 + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [ha1]
    linarith only [this, h3]
  have he1h : a1 * |v - an| / (an * (v - a1)) ≤ 1 / 2 := by
    refine he1.trans ?_
    have : δ * nr ^ (-(2 / 3) : ℝ) ≤ nr ^ (-(2 / 3) : ℝ) := by nlinarith only [hδ1, hm0]
    nlinarith only [mul_le_mul_of_nonneg_left this ha1.le, hmm]
  -- e2
  have hlog3 := UpperA4.log_le_three_rpow hc1'
  have hd3 : |d| ≤ 3 * D * c ^ (-1 : ℝ) := by
    refine hd.trans ?_
    have h1 : c ^ (-(4 / 3) : ℝ) * Real.log c ≤ 3 * c ^ (-1 : ℝ) := by
      have h2 : c ^ (-(4 / 3) : ℝ) * c ^ (1 / 3 : ℝ) = c ^ (-1 : ℝ) := by rw [← Real.rpow_add hc0]; norm_num
      nlinarith only [mul_le_mul_of_nonneg_left hlog3 (Real.rpow_nonneg hc0.le (-(4 / 3) : ℝ)), h2]
    nlinarith only [mul_le_mul_of_nonneg_left h1 hD.le]
  have he2 : |d| / (v - a1) ≤ 3 * D * c ^ (-1 : ℝ) := by
    rw [div_le_iff₀ hva']
    have : 0 ≤ 3 * D * c ^ (-1 : ℝ) := by have := Real.rpow_nonneg hc0.le (-1 : ℝ); positivity
    nlinarith only [hd3, this, hva]
  have hcm1 : c ^ (-1 : ℝ) ≤ c ^ (-(1 / 3) : ℝ) := cp_le hc1' (by norm_num)
  have he2h : |d| / (v - a1) ≤ 1 / 2 := by
    refine he2.trans ?_
    have h3 : (CΨ * κ / Kl + 3 * D + 1) * c ^ (-(1 / 3) : ℝ) ≤ 1 / 2 := by
      calc (CΨ * κ / Kl + 3 * D + 1) * c ^ (-(1 / 3) : ℝ) ≤ (CΨ * κ / Kl + 3 * D + 1) * (1 / (2 * (CΨ * κ / Kl + 3 * D + 1))) :=
            mul_le_mul_of_nonneg_left htc (by positivity)
        _ = 1 / 2 := by field_simp
    have h4 : 3 * D * c ^ (-1 : ℝ) ≤ (CΨ * κ / Kl + 3 * D + 1) * c ^ (-(1 / 3) : ℝ) := by
      have h5 : 3 * D * c ^ (-1 : ℝ) ≤ 3 * D * c ^ (-(1 / 3) : ℝ) := mul_le_mul_of_nonneg_left hcm1 (by positivity)
      have : 0 ≤ (CΨ * κ / Kl + 1) * c ^ (-(1 / 3) : ℝ) := by positivity
      nlinarith only [h5, this]
    linarith only [h3, h4]
  exact ⟨hηle, hηle.trans hκc, he1, he1h, he2, he2h⟩

theorem e7_n {σ nr : ℝ} (hnr : 1 ≤ nr) (hσ : nr ^ (2 / 3 : ℝ) ≤ kappaComb * σ) :
    (1 + |σ|) ^ (-(1 / 2) : ℝ) ≤ kappaComb ^ (1 / 2 : ℝ) * nr ^ (-(1 / 3) : ℝ) := by
  have hnr0 : 0 < nr := by linarith
  have h := inv_sqrt_le (σ := σ) (P := nr ^ (2 / 3 : ℝ)) (Real.rpow_pos_of_pos hnr0 _) hσ
  rw [← Real.rpow_mul hnr0.le] at h
  have : (2 / 3 : ℝ) * (-(1 / 2) : ℝ) = -(1 / 3) := by norm_num
  rw [this] at h
  exact h

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarR.rho_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rho_scalar

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarR.e7_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_n

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarR
