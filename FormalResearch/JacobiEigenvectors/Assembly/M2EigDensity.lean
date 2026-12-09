module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Assembly.M2BandSlope
public import FormalResearch.JacobiEigenvectors.TheoremA.SmoothSpectrum

/-!
# Paper J, Milestone M2: density of the eigenvalues from the existence part of `thm:A` (i)

Source: Paper J `app_thmA.tex`, proof of `thm:smo-spec` (paragraph "Density": every point of the band lies within `C h` of an eigenvalue); `main_results.tex` `thm:A` (i) ("`S_j` depending only on the
jets of order at most `j`", "on `[X_s^-, X_s^+]` the `S_j` are determined by the rule").

The uniqueness part of `thm:smo-spec` (`smo_unique`) and the jet dependence (`smo_jets`) take the density `EigDensity F K` as an input.  Here it is derived from the existence part, so the
uniqueness and the jet dependence need no further input:

* `eigDensity_of_thmAi : DM F K M -> ThmAi F K M -> EigDensity F K`.  The existence part gives `S_0` with the action formula; the slope of `S_0` is bounded below (`bandSlope_unconditional`), the rule at order `0`
  (`rule_truncate`) with Step 0 puts `S_0(X_k)` within `O(h)` of `pi h (k + 1/2)` (`localise_rule`), and for `Y` in the band the nominal point nearest to `S_0(Y)` gives an eigenvalue within `O(h)` of `Y`.
* `smo_unique_of_thmAi`: the uniqueness of `thm:smo-spec` (b) from `ThmAi F K M`.
* `smo_jets_of_thmAi`: `S_j` depends only on the jets of order `<= j` (`smo_jets`), from `ThmAi F' K M'` for the second family.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Finset Set FormalResearch.JacobiEigenvectors.Setting

variable {Par : Type*} [TopologicalSpace Par]

/-- The nearest nominal point: for `0 <= T <= w (n + 1)` there is `k <= n` with `|w (k + 1/2) - T| <= w/2`. -/
lemma exists_nominal_near {w T : ℝ} (hw : 0 < w) (n : ℕ) (hT0 : 0 ≤ T) (hTn : T ≤ w * (n + 1)) :
    ∃ k : ℕ, k ≤ n ∧ |w * (k + 1 / 2) - T| ≤ w / 2 := by
  set f : ℕ := ⌊T / w⌋₊ with hf
  have hf1 : (f : ℝ) ≤ T / w := Nat.floor_le (div_nonneg hT0 hw.le)
  have hf2 : T / w < f + 1 := Nat.lt_floor_add_one _
  have hf1' : w * f ≤ T := by rwa [le_div_iff₀ hw, mul_comm] at hf1
  have hf2' : T < w * (f + 1) := by rwa [div_lt_iff₀ hw, mul_comm] at hf2
  by_cases hfn : f ≤ n
  · refine ⟨f, hfn, ?_⟩
    rw [abs_le]; constructor <;> nlinarith
  · have hfn' : n + 1 ≤ f := by omega
    have hfn'' : ((n : ℝ) + 1) ≤ f := by exact_mod_cast hfn'
    have : w * ((n : ℝ) + 1) ≤ w * f := mul_le_mul_of_nonneg_left hfn'' hw.le
    refine ⟨n, le_rfl, ?_⟩
    rw [abs_le]; constructor <;> nlinarith

/-- **Density of the eigenvalues from the existence part of `thm:A` (i)** (`EigDensity`, L2.S5): `ThmAi F K M` and `DM F K M` give `EigDensity F K`. -/
theorem eigDensity_of_thmAi (F : SymbolFamily Par) (K : Set Par) (M : ℕ) (hD : DM F K M) (h : ThmAi F K M) : EigDensity F K := by
  intro hK hH hD0
  obtain ⟨δ, Cn, C, hM, S, hδ, hS, hA, hR⟩ := h hK hH hD
  have hband : ∀ μ ∈ K, F.bandLo μ < F.bandHi μ := bandLo_lt_bandHi F K M hH hD
  obtain ⟨hS0, hM0, C0, hR0⟩ := rule_truncate F K M 0 (Nat.zero_le _) (stepZeroD0 F K) hband hK hH hD0 S δ Cn hM C hδ hS hR
  obtain ⟨c0, hc0, hsl⟩ := bandSlope_unconditional hK hH hD0 hδ hS hA
  obtain ⟨Cz, hz0, hzp, hzero⟩ := stepZeroD0 F K hK hH hD0
  obtain ⟨hMpos, hrule⟩ := hR0
  set C2 : ℝ := |C0| + |Cn| * |Cz| with hC2
  have hC2nn : 0 ≤ C2 := by positivity
  refine ⟨|Cz| + (C2 + Real.pi) / (2 * c0), min (min hM0 hz0) (δ / (|Cz| + 1)),
    lt_min (lt_min hMpos hzp) (div_pos hδ (by positivity)), ?_⟩
  intro μ hμ N hN X Um hE Y hY
  have hpos : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
  have hlth := hband μ hμ
  have hL : F.step N * ((N : ℝ) + 1) = F.L := step_mul_succ_aux F N
  have hw : 0 < Real.pi * F.step N := mul_pos Real.pi_pos hpos
  have hanti := (BandSlope.strictAnti hS hδ hμ hlth hc0 (hsl μ hμ)).antitoneOn
  have hT0 : 0 ≤ S 0 μ Y := by
    have := hanti hY ⟨hlth.le, le_rfl⟩ hY.2
    rwa [hA μ hμ _ ⟨hlth.le, le_rfl⟩, actionS0_bandHi F K hH hD0 hμ] at this
  have hTn : S 0 μ Y ≤ Real.pi * F.step N * ((N : ℝ) + 1) := by
    have := hanti ⟨le_rfl, hlth.le⟩ hY hY.1
    rw [hA μ hμ _ ⟨le_rfl, hlth.le⟩, actionS0_bandLo F K hH hD0 hμ] at this
    nlinarith [hL]
  obtain ⟨k0, hk0, hk0near⟩ := exists_nominal_near hw N hT0 hTn
  set k : Fin (N + 1) := ⟨k0, Nat.lt_succ_of_le hk0⟩ with hk
  have hloc := localise_rule hS0 hband hrule hzero hδ hμ (hN : F.step N ≤ min (min hM0 hz0) (δ / (|Cz| + 1))) hE k
  obtain ⟨hd, hrl⟩ := hloc
  refine ⟨k, ?_⟩
  have hcm := clampB_mem hlth.le (X k)
  have h1 := BandSlope.sub_ge hS hδ hμ hlth hc0.le (hsl μ hμ) hcm hY
  have h2 : |S 0 μ (clampB (F.bandLo μ) (F.bandHi μ) (X k)) - S 0 μ Y| ≤ (C2 + Real.pi / 2) * F.step N := by
    have e : S 0 μ (clampB (F.bandLo μ) (F.bandHi μ) (X k)) - S 0 μ Y =
        (S 0 μ (clampB (F.bandLo μ) (F.bandHi μ) (X k)) - Real.pi * F.step N * ((k : ℕ) + 1 / 2)) +
          (Real.pi * F.step N * ((k : ℕ) + 1 / 2) - S 0 μ Y) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have : |Real.pi * F.step N * ((k : ℕ) + 1 / 2) - S 0 μ Y| ≤ Real.pi * F.step N / 2 := hk0near
    nlinarith [hrl, this]
  have h3 : |clampB (F.bandLo μ) (F.bandHi μ) (X k) - Y| ≤ (C2 + Real.pi / 2) * F.step N / (2 * c0) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  calc |X k - Y| = |(X k - clampB (F.bandLo μ) (F.bandHi μ) (X k)) + (clampB (F.bandLo μ) (F.bandHi μ) (X k) - Y)| := by ring_nf
    _ ≤ |X k - clampB (F.bandLo μ) (F.bandHi μ) (X k)| + |clampB (F.bandLo μ) (F.bandHi μ) (X k) - Y| := abs_add_le _ _
    _ ≤ |Cz| * F.step N + (C2 + Real.pi / 2) * F.step N / (2 * c0) := add_le_add hd h3
    _ ≤ (|Cz| + (C2 + Real.pi) / (2 * c0)) * F.step N := by
        have : (C2 + Real.pi / 2) * F.step N / (2 * c0) ≤ (C2 + Real.pi) / (2 * c0) * F.step N := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (by positivity)
        nlinarith

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.eigDensity_of_thmAi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.eigDensity_of_thmAi

/-- **`ThmSmoSpec` (b), uniqueness of the `S_j` on the band, from the existence part**: given `ThmAi F K M`, two families `S, S'` with `SmoothExt` and `EigenRule` agree on `[X_s^-, X_s^+]`
(no `EigDensity` or other input). -/
theorem thmSmoSpec_unique_of_thmAi (F : SymbolFamily Par) (K : Set Par) (M : ℕ) (h : ThmAi F K M) :
    IsCompact K → HypOn F K → DM F K M →
    ∀ (S S' : ℕ → Par → ℝ → ℝ) (δ δ' Cn Cn' hM hM' C C' : ℝ), 0 < δ → 0 < δ' →
      SmoothExt F K M S δ Cn → EigenRule F K M S hM C → SmoothExt F K M S' δ' Cn' → EigenRule F K M S' hM' C' →
        ∀ μ ∈ K, ∀ j ≤ M, ∀ X ∈ Set.Icc (F.bandLo μ) (F.bandHi μ), S j μ X = S' j μ X :=
  fun hK hH hD => thmSmoSpec_unique F K M (eigDensity_of_thmAi F K M hD h) (stepZeroD0 F K) hK hH hD

/-- **`thm:A` (i): `S_j` depends only on the jets of order `<= j`**, from the existence part for the second family.  `F, F'` have the same `L` and the same jets `G_i, B_i`, `i <= j`, on `[0, L]`;
`S` (for `F`, order `M >= j`) and `S'` (for `F'`, order `M' >= j`) satisfy `SmoothExt` and the rule; `ThmAi F' K M'` is the existence part for `F'`.  Then `S_i = S'_i` on the band for `i <= j`. -/
theorem smo_jets_of_thmAi (F F' : SymbolFamily Par) (K : Set Par) (M M' j : ℕ) (hjM : j ≤ M) (hjM' : j ≤ M')
    (hex' : ThmAi F' K M') (hK : IsCompact K) (hH : HypOn F K) (hH' : HypOn F' K) (hD : DM F K M) (hD' : DM F' K M') (hL : F'.L = F.L)
    (hjets : ∀ μ ∈ K, ∀ i ≤ j, ∀ s ∈ Icc 0 F.L, F'.G i μ s = F.G i μ s ∧ F'.B i μ s = F.B i μ s)
    (S S' : ℕ → Par → ℝ → ℝ) (δ δ' Cn Cn' hM hM' C C' : ℝ) (hδ : 0 < δ) (hδ' : 0 < δ')
    (h1 : SmoothExt F K M S δ Cn) (h2 : EigenRule F K M S hM C) (h3 : SmoothExt F' K M' S' δ' Cn') (h4 : EigenRule F' K M' S' hM' C') :
    ∀ μ ∈ K, ∀ i ≤ j, ∀ X ∈ Icc (F.bandLo μ) (F.bandHi μ), S i μ X = S' i μ X :=
  smo_jets F F' K M M' j hjM hjM' (stepZeroD0 F K) (stepZeroD0 F' K) (eigDensity_of_thmAi F' K M' hD' hex') hK hH hH' hD hD' hL hjets
    S S' δ δ' Cn Cn' hM hM' C C' hδ hδ' h1 h2 h3 h4

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.thmSmoSpec_unique_of_thmAi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.thmSmoSpec_unique_of_thmAi

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.smo_jets_of_thmAi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.smo_jets_of_thmAi

end FormalResearch.JacobiEigenvectors.TheoremA

end
