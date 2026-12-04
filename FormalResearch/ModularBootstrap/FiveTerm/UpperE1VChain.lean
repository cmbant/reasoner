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

/-- The derivative chain of `V = τ̂^{-1}`, over `D : OuterTipDatum`. -/
theorem tauHatInvOf_chain (D : OuterTipDatum) (P : CutoffParams) : ∃ B Kw : ℝ, 1 ≤ B ∧ 1 ≤ Kw ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∃ t1 t2 t3 : ℝ → ℝ, (∀ x : ℝ, xiStar < x → Ch (tauHatOf D P c) t1 t2 t3 x) ∧
      (∀ x : ℝ, xiStar + Kw / c < x → x ≤ xiStar + 1 →
        1 / 2 ≤ t1 x ∧ |t1 x| ≤ B ∧ |t2 x| ≤ B * (1 + c⁻¹ * ((x - xiStar) ^ 2)⁻¹) ∧
          |t3 x| ≤ B * (1 + c⁻¹ * ((x - xiStar) ^ 3)⁻¹)) ∧
      ∀ s : ℝ, 3 / 4 * lam c < s → s < 1 / 2 →
        xiStar + Kw / c < tauHatInvOf D P c s ∧ tauHatInvOf D P c s ≤ xiStar + 1 ∧
          tauHatOf D P c (tauHatInvOf D P c s) = s ∧
          Ch (tauHatInvOf D P c) (fun y => (t1 (tauHatInvOf D P c y))⁻¹)
            (fun y => -(t2 (tauHatInvOf D P c y) * ((t1 (tauHatInvOf D P c y))⁻¹) ^ 3))
            (fun y => -(t3 (tauHatInvOf D P c y) * ((t1 (tauHatInvOf D P c y))⁻¹) ^ 4 +
              3 * t2 (tauHatInvOf D P c y) * ((t1 (tauHatInvOf D P c y))⁻¹) ^ 2 *
                (-(t2 (tauHatInvOf D P c y) * ((t1 (tauHatInvOf D P c y))⁻¹) ^ 3)))) s := by
  obtain ⟨B, Kw, hB, hKw, c1j, hc1j, hj⟩ := tauHatOf_jet2 D P
  obtain ⟨c1t, hc1t, htinv⟩ := tauHatInvOf_spec D P
  obtain ⟨c1l, hc1l, hlip⟩ := tauHatInvOf_lip D P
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
  have hlow : xiStar + Kw / c < tauHatInvOf D P c s := by linarith
  refine ⟨hlow, a2, a3, ?_⟩
  have hKpos : 0 < Kw / c := by positivity
  have hx := hch (tauHatInvOf D P c s) (by linarith)
  have hne : t1 (tauHatInvOf D P c s) ≠ 0 := by
    have := (hb _ hlow a2).1
    linarith
  have hlipw : LipschitzOnWith 2 (tauHatInvOf D P c) (Icc (3 / 4 * lam c) (1 / 2)) := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
    rw [Real.dist_eq, Real.dist_eq]
    simpa using hlip c hcl u v hu.1 hu.2 hv.1 hv.2
  have hcont : ContinuousAt (tauHatInvOf D P c) s :=
    hlipw.continuousOn.continuousAt (Icc_mem_nhds hs1 hs2)
  have hinv : ∀ᶠ y in 𝓝 s, tauHatOf D P c (tauHatInvOf D P c y) = y := by
    filter_upwards [Ioo_mem_nhds hs1 hs2] with y hy
    exact (htinv c hct y hy.1.le hy.2.le).2.2
  exact Ch.inv_of_left_inverse hx hne hcont hinv

/-- The derivative chain of `V = τ̂^{-1}`, Virasoro instance of `tauHatInvOf_chain`. -/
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
  obtain ⟨B, Kw, hB, hKw, c1, hc1, h⟩ := tauHatInvOf_chain virasoroOuterTipDatum P
  refine ⟨B, Kw, hB, hKw, c1, hc1, fun c hc => ?_⟩
  obtain ⟨t1, t2, t3, hch, hb, hs⟩ := h c hc
  refine ⟨t1, t2, t3, fun x hx => ?_, hb, fun s hs1 hs2 => ?_⟩
  · obtain ⟨d0, d1, d2⟩ := hch x hx
    exact ⟨d0.congr_of_eventuallyEq
      ((show ∀ᶠ y in 𝓝 x, xiStar < y from Ioi_mem_nhds hx).mono fun y hy =>
        (tauHatOf_virasoro P c hy.le).symm), d1, d2⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hs s hs1 hs2
    have hf : tauHatInvOf virasoroOuterTipDatum P c = tauHatInv P c :=
      funext fun s => tauHatInvOf_virasoro P c s
    simp only [hf, tauHatInvOf_virasoro] at a1 a2 a3 a4
    refine ⟨a1, a2, ?_, a4⟩
    have hc0 : 0 < c := by linarith
    have hKc : 0 < Kw / c := div_pos (by linarith) hc0
    rw [← tauHatOf_virasoro P c (by linarith)]
    exact a3

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.tauHatInvOf_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHatInvOf_chain

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.tauHatInv_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHatInv_chain

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
