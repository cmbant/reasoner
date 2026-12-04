module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1XSize
public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatum

/-!
# FIVE-U package E6, step S1t: the tiny-site widths `ε'_k² ≤ K² M λ³`

`ε'_k = η_k (χ^sh)'(k) = η_k xj1(k)`.  With `a xj1(a) ≤ K λ a^{2/3}` (`chiSh_sizes`) and an E1-type height bound
`η_k² ≤ M λ k^{2/3}` one gets `ε'_k² ≤ K² M λ³` for `1 ≤ k ≤ k_tip c/4`; in particular `Σ_{k ≤ N} ε'_k² ≤ K² M N λ³ = O(c⁻¹)`.
Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.FiveTerm.UpperE1

lemma etaOf_nonneg (D : UpperDatum) (P : UpperParams) (c : ℝ) (k : ℕ) : 0 ≤ etaOf D P c k := by
  unfold etaOf etaOfCoshm1
  have h : 1 ≤ 1 + max (coshm1Of D P c k) 0 := by linarith [le_max_right (coshm1Of D P c k) 0]
  have := Real.arcosh_nonneg h
  positivity

theorem epsPrimeOf_sq_le (D : UpperDatum) (P : CutoffParams) :
    ∃ K c1 : ℝ, 1 ≤ K ∧ 1 ≤ c1 ∧ ∀ (Q : UpperParams), Q.toCutoffParams = P →
      ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ kTip / 4 * c → ∀ M : ℝ, 0 ≤ M →
        etaOf D Q c k ^ 2 ≤ M * lam c * (k : ℝ) ^ (2 / 3 : ℝ) →
        epsPrimeOf D Q c k ^ 2 ≤ K ^ 2 * M * lam c ^ 3 := by
  obtain ⟨K, hK, c1, hc1, hsz⟩ := chiShOf_sizes D.toOuterStripDatum P
  refine ⟨K, c1, hK, hc1, fun Q hQ c hc k hk hkc M hM hη => ?_⟩
  subst hQ
  have hc0 : 0 < c := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨-, -, -, -, -, hx0, -, hxK, -, -⟩ := hsz c hc (k : ℝ) hk1 hkc
  have hlam : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  have hp : 0 < (k : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hk0 _
  have hep : epsPrimeOf D Q c k = etaOf D Q c k * xj1Of D.toOuterStripDatum Q.toCutoffParams c (k : ℝ) := by
    unfold epsPrimeOf xj1Of; rw [div_eq_mul_inv]
  rw [hep, mul_pow]
  set x1 := xj1Of D.toOuterStripDatum Q.toCutoffParams c (k : ℝ)
  have h1 : ((k : ℝ) * x1) ^ 2 ≤ (K * (lam c * (k : ℝ) ^ (2 / 3 : ℝ))) ^ 2 := by
    have := hxK; unfold epsA at this
    exact pow_le_pow_left₀ (by positivity) this 2
  have hcube : ((k : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (k : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]; norm_num
  have h2 : etaOf D Q c k ^ 2 * ((k : ℝ) * x1) ^ 2 ≤
      (M * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) * (K * (lam c * (k : ℝ) ^ (2 / 3 : ℝ))) ^ 2 :=
    mul_le_mul hη h1 (by positivity) (by positivity)
  have e : (M * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) * (K * (lam c * (k : ℝ) ^ (2 / 3 : ℝ))) ^ 2 =
      K ^ 2 * M * lam c ^ 3 * ((k : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by ring
  rw [e, hcube] at h2
  have e2 : etaOf D Q c k ^ 2 * ((k : ℝ) * x1) ^ 2 = etaOf D Q c k ^ 2 * x1 ^ 2 * (k : ℝ) ^ 2 := by ring
  rw [e2] at h2
  exact le_of_mul_le_mul_right h2 (by positivity)

lemma eta_nonneg (P : UpperParams) (c : ℝ) (k : ℕ) : 0 ≤ eta P c k := by
  unfold eta etaOfCoshm1
  have h : 1 ≤ 1 + max (coshm1 P c k) 0 := by linarith [le_max_right (coshm1 P c k) 0]
  have := Real.arcosh_nonneg h
  positivity

theorem epsPrime_sq_le (P : CutoffParams) : ∃ K c1 : ℝ, 1 ≤ K ∧ 1 ≤ c1 ∧ ∀ (Q : UpperParams), Q.toCutoffParams = P →
    ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ kTip / 4 * c → ∀ M : ℝ, 0 ≤ M →
      eta Q c k ^ 2 ≤ M * lam c * (k : ℝ) ^ (2 / 3 : ℝ) → epsPrime Q c k ^ 2 ≤ K ^ 2 * M * lam c ^ 3 := by
  obtain ⟨K, hK, c1, hc1, hsz⟩ := chiSh_sizes P
  refine ⟨K, c1, hK, hc1, fun Q hQ c hc k hk hkc M hM hη => ?_⟩
  subst hQ
  have hc0 : 0 < c := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨-, -, -, -, -, hx0, -, hxK, -, -⟩ := hsz c hc (k : ℝ) hk1 hkc
  have hlam : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  have hp : 0 < (k : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hk0 _
  have hep : epsPrime Q c k = eta Q c k * xj1 Q.toCutoffParams c (k : ℝ) := by
    unfold epsPrime xj1; rw [div_eq_mul_inv]
  rw [hep, mul_pow]
  set x1 := xj1 Q.toCutoffParams c (k : ℝ)
  have h1 : ((k : ℝ) * x1) ^ 2 ≤ (K * (lam c * (k : ℝ) ^ (2 / 3 : ℝ))) ^ 2 := by
    have := hxK; unfold epsA at this
    exact pow_le_pow_left₀ (by positivity) this 2
  have hcube : ((k : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (k : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]; norm_num
  have h2 : eta Q c k ^ 2 * ((k : ℝ) * x1) ^ 2 ≤
      (M * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) * (K * (lam c * (k : ℝ) ^ (2 / 3 : ℝ))) ^ 2 :=
    mul_le_mul hη h1 (by positivity) (by positivity)
  have e : (M * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) * (K * (lam c * (k : ℝ) ^ (2 / 3 : ℝ))) ^ 2 =
      K ^ 2 * M * lam c ^ 3 * ((k : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by ring
  rw [e, hcube] at h2
  have e2 : eta Q c k ^ 2 * ((k : ℝ) * x1) ^ 2 = eta Q c k ^ 2 * x1 ^ 2 * (k : ℝ) ^ 2 := by ring
  rw [e2] at h2
  exact le_of_mul_le_mul_right h2 (by positivity)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.epsPrime_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms epsPrime_sq_le

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
