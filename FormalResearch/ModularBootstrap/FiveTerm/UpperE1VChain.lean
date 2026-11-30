module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1TauD
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1TaperBound

/-!
# FIVE-U package E1, the derivative chain of `V = τ̂^{-1}` (Lemma C11 (1), taper derivative clauses)

`tauHatInv_chain`: for `c` large and every level `s ∈ (3λ/4, 1/2)`, `V s ∈ (ξ_* + K_w/c, ξ_* + 1]`, `τ̂ (V s) = s`
and `V` has the chain `V' = 1/t1(V)`, `V'' = -t2 V'^3`, `V''' = -(t3 V'^4 + 3 t2 V'^2 V'')` at `s`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped

theorem tauHatInv_chain (P : CutoffParams) : ∃ B Kw : ℝ, 1 ≤ B ∧ 1 ≤ Kw ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∃ t1 t2 t3 : ℝ → ℝ, (∀ x : ℝ, xiStar < x → Ch (tauHat P c) t1 t2 t3 x) ∧
      (∀ x : ℝ, xiStar + Kw / c < x → x ≤ xiStar + 1 →
        1 / 2 ≤ t1 x ∧ |t1 x| ≤ B ∧ |t2 x| ≤ B * (1 + c⁻¹ * ((x - xiStar) ^ 2)⁻¹) ∧
          |t3 x| ≤ B * (1 + c⁻¹ * ((x - xiStar) ^ 3)⁻¹)) ∧
      ∀ s : ℝ, 3 / 4 * lam c < s → s < 1 / 2 →
        xiStar + Kw / c < tauHatInv P c s ∧ tauHatInv P c s ≤ xiStar + 1 ∧
          tauHat P c (tauHatInv P c s) = s ∧
          Ch (tauHatInv P c) (fun y => (t1 (tauHatInv P c y))⁻¹)
            (fun y => -(t2 (tauHatInv P c y) * ((t1 (tauHatInv P c y))⁻¹) ^ 3))
            (fun y => -(t3 (tauHatInv P c y) * ((t1 (tauHatInv P c y))⁻¹) ^ 4 +
              3 * t2 (tauHatInv P c y) * ((t1 (tauHatInv P c y))⁻¹) ^ 2 *
                (-(t2 (tauHatInv P c y) * ((t1 (tauHatInv P c y))⁻¹) ^ 3)))) s := by
  obtain ⟨B, Kw, hB, hKw, c1j, hc1j, hj⟩ := tauHat_jet2 P
  obtain ⟨c1t, hc1t, htinv⟩ := tauHatInv_spec P
  obtain ⟨c1l, hc1l, hlip⟩ := tauHatInv_lip P
  have hC1 := c1K0_pos
  obtain ⟨cL, hcL, hL⟩ := lam_mul_large (4 * (1 + c1K0) * Kw)
  refine ⟨B, Kw, hB, hKw, max (max c1j c1t) (max c1l cL), le_trans hc1j ((le_max_left _ _).trans (le_max_left _ _)),
    fun c hc => ?_⟩
  have hcj : c1j ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hct : c1t ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcl : c1l ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hcL : cL ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hc0 : 0 < c := by linarith
  obtain ⟨t1, t2, t3, hch, hb⟩ := hj c hcj
  refine ⟨t1, t2, t3, hch, hb, fun s hs1 hs2 => ?_⟩
  obtain ⟨a1, a2, a3⟩ := htinv c hct s hs1.le hs2.le
  have hKc : Kw / c ≤ lam c / (4 * (1 + c1K0)) := by
    rw [div_le_div_iff₀ hc0 (by positivity)]; linarith only [hL c hcL]
  have hlow : xiStar + Kw / c < tauHatInv P c s := by linarith
  refine ⟨hlow, a2, a3, ?_⟩
  have hKpos : 0 < Kw / c := by positivity
  have hx := hch (tauHatInv P c s) (by linarith)
  have hne : t1 (tauHatInv P c s) ≠ 0 := by
    have := (hb _ hlow a2).1
    linarith
  have hlipw : LipschitzOnWith 2 (tauHatInv P c) (Icc (3 / 4 * lam c) (1 / 2)) := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
    rw [Real.dist_eq, Real.dist_eq]
    simpa using hlip c hcl u v hu.1 hu.2 hv.1 hv.2
  have hcont : ContinuousAt (tauHatInv P c) s :=
    hlipw.continuousOn.continuousAt (Icc_mem_nhds hs1 hs2)
  have hinv : ∀ᶠ y in 𝓝 s, tauHat P c (tauHatInv P c y) = y := by
    filter_upwards [Ioo_mem_nhds hs1 hs2] with y hy
    exact (htinv c hct y hy.1.le hy.2.le).2.2
  exact Ch.inv_of_left_inverse hx hne hcont hinv

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.tauHatInv_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHatInv_chain

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
