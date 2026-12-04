module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5BridgeGlobal
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Cmp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7SplitFinal

/-!
# FIVE-U package E7, part 25: the real-variable site curve and widths in the `σ̂` chart (E7.8b (a))

`e7_interp`: for the parameter range of `E8`'s `bridge_global` there are global `ScaleHyp` function `s` with
`s a = σ̂(χ̃(a))` on `[1, 2N]` and global `WeightHyp` function `w` with `w k = ε̂_k²` exactly for `n_0 < k ≤ N`, `2a_0 ≤ k`, and
`|w k - ε̂_k²| ≤ C_θ (c⁻¹ log c + N⁻²) s'(k)²` for `N < k ≤ 3N/2`.  It is `bridge_global` rescaled by `κ_comb⁻¹`
(`ε_{k,u} = κ_comb ε̂_k`).  Class: proved.
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE8
  FormalResearch.ModularBootstrap.FiveTerm.UpperE6 FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem e7_interp : ∃ a0 : ℝ, 1 ≤ a0 ∧ ∃ νs : ℝ, 0 < νs ∧ ∃ Km : ℝ → ℝ, ∀ P0 : CutoffParams, P0.ν0 ≤ νs →
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ P : UpperParams, P.toCutoffParams = P0 → Km P0.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI →
      ∃ Cθ c1 : ℝ, 0 ≤ Cθ ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
        ∃ s s1 s2 s3 w w1 w2 : ℝ → ℝ, ScaleHyp s s1 s2 s3 C0 ∧
          (∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P0 c : ℝ) → s a = sigmaHat P0 c (chiTilde P0 c a)) ∧
          WeightHyp w w1 w2 C0 ∧
          (∀ k : ℕ, P.n0 < k → 2 * a0 ≤ (k : ℝ) → k ≤ Nsplit P0 c → w (k : ℝ) = epsHat P c k ^ 2) ∧
          ∀ k : ℕ, Nsplit P0 c < k → 2 * k ≤ 3 * Nsplit P0 c →
            |w (k : ℝ) - epsHat P c k ^ 2| ≤
              Cθ * (c ^ (-1 : ℝ) * Real.log c + 1 / (Nsplit P0 c : ℝ) ^ 2) * s1 (k : ℝ) ^ 2 := by
  obtain ⟨a0, ha0, νs, hνs, Km, hbr⟩ := bridge_global
  refine ⟨a0, ha0, νs, hνs, Km, fun P0 hν => ?_⟩
  obtain ⟨C0, hC0, Ch, hCh, hP⟩ := hbr P0 hν
  have hκ := kappaComb_pos
  refine ⟨C0, hC0, fun P hP0 hK hCI => ?_⟩
  obtain ⟨Cθ, c1, hCθ, hc1, hc⟩ := hP P hP0 hK hCI
  subst hP0
  have hν0 := P.ν0_pos
  refine ⟨Cθ, max c1 (4 / P.ν0), hCθ, hc1.trans (le_max_left _ _), fun c hcc => ?_⟩
  have hc1' : c1 ≤ c := (le_max_left _ _).trans hcc
  have hc4 : 4 / P.ν0 ≤ c := (le_max_right _ _).trans hcc
  have hcN : 2 / P.ν0 ≤ c := by
    have : 2 / P.ν0 ≤ 4 / P.ν0 := div_le_div_of_nonneg_right (by norm_num) hν0.le
    linarith
  have hNge := nsplit_ge P.toCutoffParams hcN
  have hN2 : (2 : ℝ) ≤ Nsplit P.toCutoffParams c := by
    have : 4 ≤ P.ν0 * c := by rwa [div_le_iff₀ hν0, mul_comm] at hc4
    linarith [hNge.2]
  obtain ⟨t, t1, t2, t3, hS, hts, -, ⟨w, w1, w2, hW, hwe, hwb⟩, -⟩ := hc c hc1'
  have hκi : 0 < kappaComb⁻¹ := inv_pos.2 hκ
  have hκ2 : 0 < (kappaComb⁻¹) ^ 2 := by positivity
  have hS' := scaleHyp_smul hS hκi
  have hW' := weightHyp_smul hW hκ2
  have hue : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
      epsU P c k = kappaComb * epsHat P c k := fun k hk2 hk2N => by
    unfold epsU epsHat
    rw [if_pos ⟨hk2, hk2N⟩]
  have hsq : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
      (kappaComb⁻¹) ^ 2 * epsU P c k ^ 2 = epsHat P c k ^ 2 := fun k hk hkN => by
    rw [hue k hk hkN]; field_simp
  refine ⟨_, _, _, _, _, _, _, hS', fun a ha ha2 => ?_, hW', fun k hk hka hkN => ?_, fun k hkN hk32 => ?_⟩
  · show kappaComb⁻¹ * t a = _
    rw [hts a ha ha2]; field_simp
  · have hk2' : 2 ≤ k := by
      have : (2 : ℝ) ≤ k := by linarith [ha0]
      exact_mod_cast this
    show (kappaComb⁻¹) ^ 2 * w (k : ℝ) = _
    rw [hwe k hk hka hkN, hsq k hk2' (by omega)]
  · have hk2' : 2 ≤ k := by omega
    have hb := hwb k hkN hk32
    show |(kappaComb⁻¹) ^ 2 * w (k : ℝ) - epsHat P c k ^ 2| ≤ _
    have e1 : (kappaComb⁻¹) ^ 2 * w (k : ℝ) - epsHat P c k ^ 2 =
        (kappaComb⁻¹) ^ 2 * (w (k : ℝ) - epsU P c k ^ 2) := by
      rw [mul_sub, hsq k hk2' (by omega)]
    rw [e1, abs_mul, abs_of_pos hκ2]
    calc (kappaComb⁻¹) ^ 2 * |w (k : ℝ) - epsU P c k ^ 2|
        ≤ (kappaComb⁻¹) ^ 2 * (Cθ * (c ^ (-1 : ℝ) * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) *
          t1 (k : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hb hκ2.le
      _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7_interp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_interp

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

theorem e7_interpOf (D : UpperDatum) : ∃ a0 : ℝ, 1 ≤ a0 ∧ ∃ νs : ℝ, 0 < νs ∧ ∃ Km : ℝ → ℝ, ∀ P0 : CutoffParams, P0.ν0 ≤ νs →
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ P : UpperParams, P.toCutoffParams = P0 → Km P0.ν0 ≤ P.Kδ → 2 * P.Cbuf + 8 ≤ P.CI →
      ∃ Cθ c1 : ℝ, 0 ≤ Cθ ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
        ∃ s s1 s2 s3 w w1 w2 : ℝ → ℝ, ScaleHyp s s1 s2 s3 C0 ∧
          (∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P0 c : ℝ) → s a = sigmaHatOf D.toOuterTipDatum P0 c (chiTildeOf D.toOuterTipDatum P0 c a)) ∧
          WeightHyp w w1 w2 C0 ∧
          (∀ k : ℕ, P.n0 < k → 2 * a0 ≤ (k : ℝ) → k ≤ Nsplit P0 c → w (k : ℝ) = epsHatOf D P c k ^ 2) ∧
          ∀ k : ℕ, Nsplit P0 c < k → 2 * k ≤ 3 * Nsplit P0 c →
            |w (k : ℝ) - epsHatOf D P c k ^ 2| ≤
              Cθ * (c ^ (-1 : ℝ) * Real.log c + 1 / (Nsplit P0 c : ℝ) ^ 2) * s1 (k : ℝ) ^ 2 := by
  obtain ⟨a0, ha0, νs, hνs, Km, hbr⟩ := bridge_globalOf D
  refine ⟨a0, ha0, νs, hνs, Km, fun P0 hν => ?_⟩
  obtain ⟨C0, hC0, Ch, hCh, hP⟩ := hbr P0 hν
  have hκ := kappaComb_pos
  refine ⟨C0, hC0, fun P hP0 hK hCI => ?_⟩
  obtain ⟨Cθ, c1, hCθ, hc1, hc⟩ := hP P hP0 hK hCI
  subst hP0
  have hν0 := P.ν0_pos
  refine ⟨Cθ, max c1 (4 / P.ν0), hCθ, hc1.trans (le_max_left _ _), fun c hcc => ?_⟩
  have hc1' : c1 ≤ c := (le_max_left _ _).trans hcc
  have hc4 : 4 / P.ν0 ≤ c := (le_max_right _ _).trans hcc
  have hcN : 2 / P.ν0 ≤ c := by
    have : 2 / P.ν0 ≤ 4 / P.ν0 := div_le_div_of_nonneg_right (by norm_num) hν0.le
    linarith
  have hNge := nsplit_ge P.toCutoffParams hcN
  have hN2 : (2 : ℝ) ≤ Nsplit P.toCutoffParams c := by
    have : 4 ≤ P.ν0 * c := by rwa [div_le_iff₀ hν0, mul_comm] at hc4
    linarith [hNge.2]
  obtain ⟨t, t1, t2, t3, hS, hts, -, ⟨w, w1, w2, hW, hwe, hwb⟩, -⟩ := hc c hc1'
  have hκi : 0 < kappaComb⁻¹ := inv_pos.2 hκ
  have hκ2 : 0 < (kappaComb⁻¹) ^ 2 := by positivity
  have hS' := scaleHyp_smul hS hκi
  have hW' := weightHyp_smul hW hκ2
  have hue : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
      UpperE8.epsUOf D P c k = kappaComb * epsHatOf D P c k := fun k hk2 hk2N => by
    unfold UpperE8.epsUOf epsHatOf
    rw [if_pos ⟨hk2, hk2N⟩]
  have hsq : ∀ k : ℕ, 2 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c →
      (kappaComb⁻¹) ^ 2 * UpperE8.epsUOf D P c k ^ 2 = epsHatOf D P c k ^ 2 := fun k hk hkN => by
    rw [hue k hk hkN]; field_simp
  refine ⟨_, _, _, _, _, _, _, hS', fun a ha ha2 => ?_, hW', fun k hk hka hkN => ?_, fun k hkN hk32 => ?_⟩
  · show kappaComb⁻¹ * t a = _
    rw [hts a ha ha2]; field_simp
  · have hk2' : 2 ≤ k := by
      have : (2 : ℝ) ≤ k := by linarith [ha0]
      exact_mod_cast this
    show (kappaComb⁻¹) ^ 2 * w (k : ℝ) = _
    rw [hwe k hk hka hkN, hsq k hk2' (by omega)]
  · have hk2' : 2 ≤ k := by omega
    have hb := hwb k hkN hk32
    show |(kappaComb⁻¹) ^ 2 * w (k : ℝ) - epsHatOf D P c k ^ 2| ≤ _
    have e1 : (kappaComb⁻¹) ^ 2 * w (k : ℝ) - epsHatOf D P c k ^ 2 =
        (kappaComb⁻¹) ^ 2 * (w (k : ℝ) - UpperE8.epsUOf D P c k ^ 2) := by
      rw [mul_sub, hsq k hk2' (by omega)]
    rw [e1, abs_mul, abs_of_pos hκ2]
    calc (kappaComb⁻¹) ^ 2 * |w (k : ℝ) - UpperE8.epsUOf D P c k ^ 2|
        ≤ (kappaComb⁻¹) ^ 2 * (Cθ * (c ^ (-1 : ℝ) * Real.log c + 1 / (Nsplit P.toCutoffParams c : ℝ) ^ 2) *
          t1 (k : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hb hκ2.le
      _ = _ := by ring


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7_interpOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_interpOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
