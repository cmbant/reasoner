module

public import FormalResearch.ModularBootstrap.Upper.Rigidity.SpectrumCorollaryRefine
public import FormalResearch.ModularBootstrap.Upper.Rigidity.SpectrumDegeneracy
public import FormalResearch.ModularBootstrap.Upper.Rigidity.SpectrumRatioLimit
public import FormalResearch.ModularBootstrap.Upper.Rigidity.SpectrumDecimals
public import FormalResearch.ModularBootstrap.Upper.Rigidity.ClusterBarycentre

/-!
# Corollary `sr:cor` as one statement, for abstract measures with the Airy vague limit

Source: `CFT/modular_bootstrap/paper/spectral_rigidity.tex`, Corollary `sr:cor` (spectrum in `t`).

`SrCorConclusion prob c ν` bundles every clause of the corollary for the sequence of measures `ν_j` at
parameters `c_j` (the paper's `c'_j`) in one `Prop`, in the paper's form:

1. the Cardy-normalised cluster weight `c^{-1/3} Σ_{𝒞_n} d/(2πV) → c_*/Ai'(a_n)²`, for the closed and the
   open window;
2. the positions `(t - ξ̄ c)c^{-1/3} = (|a_n|/|a_1|) A_opt + O(r) + o(1)` on `{|u(t) - a_n| ≤ r}`;
3. heavy atoms lie in clusters;
4. the barycentres of `𝒞_1`, `𝒞_2` satisfy `(t̄_2 - t̄_1)c^{-1/3} → (|a_2|/|a_1| - 1) A_opt`;
5. the single-level ratios `d_n/(ρ_C(t_n)(t_{n+1} - t_{n-1})/2) → R_n`, and `R_n → 1`;
6. the degeneracy `log D_1(r)` of `sr:eD1` (for every cluster, with the same remainder), and its `o(c^{1/3})`
   form for a shrinking window;
7. the constant `c_* = 0.118326` (six decimals).

`srCor_of_vague`: these hold whenever `c_j → ∞`, `μ_j = μ_{S_j}` are locally finite and converge vaguely to the
Airy measure (the conclusion of Theorem `Σ`).  The quoted decimals other than `c_*` (`0.20705`, `R_n =
0.9744, ...`) are script-checked numerics and are not part of the statement.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Real

namespace FormalResearch.ModularBootstrap.Upper.Rigidity

open FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Duality

/-- The clauses of Corollary `sr:cor` for measures `ν_j` at parameters `c_j` (see the module docstring). -/
def SrCorConclusion (prob : FixedWeightProblem) (c : ℕ → ℝ) (ν : ℕ → Measure ℝ) : Prop :=
  (∀ (i : ℕ) {r : ℝ}, 0 < r → (∀ k, k ≠ i → 2 * r ≤ |airyNode k - airyNode i|) →
    Tendsto (fun j => (clusterWeight prob (c j) (ν j)
        (Icc (airyNode i - r) (airyNode i + r))).toReal / (c j) ^ ((1 : ℝ) / 3)) atTop
      (𝓝 (cStar * airyNodeWeight i)) ∧
    Tendsto (fun j => (clusterWeight prob (c j) (ν j)
        (Ioo (airyNode i - r) (airyNode i + r))).toReal / (c j) ^ ((1 : ℝ) / 3)) atTop
      (𝓝 (cStar * airyNodeWeight i))) ∧
  (∀ (i : ℕ) {r : ℝ}, 0 < r → ∀ {ε : ℝ}, 0 < ε → ∀ᶠ j in atTop, ∀ t : ℝ, 0 ≤ t →
    |uAiry (c j) t - airyNode i| ≤ r →
      |(t - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) - |airyNode i| / |airyNode 0| * Aopt| ≤
        cStar * r + ε) ∧
  (∀ {K : Set ℝ}, IsCompact K → ∀ {δ : ℝ}, 0 < δ → ∀ {r : ℝ}, 0 < r → ∀ᶠ j in atTop, ∀ t : ℝ,
    0 < t → uAiry (c j) t ∈ K → ENNReal.ofReal δ ≤ ν j {t} * spectralDensity prob (c j) t →
      ∃ i, |uAiry (c j) t - airyNode i| < r) ∧
  (∀ {ρ : ℝ}, 0 < ρ → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ᶠ j in atTop,
    |(clusterBarycentre prob (c j) (ν j) (Icc (airyNode 1 - r) (airyNode 1 + r)) -
        clusterBarycentre prob (c j) (ν j) (Icc (airyNode 0 - r) (airyNode 0 + r))) /
        (c j) ^ ((1 : ℝ) / 3) - (|airyZero 2| / |airyZero 1| - 1) * Aopt| ≤ ρ) ∧
  (∀ (m : ℕ) {r : ℝ}, 0 < r →
    (∀ i, m ≤ i → i ≤ m + 2 → ∀ k, k ≠ i → 2 * r ≤ |airyNode k - airyNode i|) →
    ∀ τ : ℕ → ℕ → ℝ,
    (∀ i, m ≤ i → i ≤ m + 2 → ∀ᶠ j in atTop,
      ν j ((uAiry (c j) ⁻¹' Icc (airyNode i - r) (airyNode i + r) ∩ Ioi 0) \ {τ i j}) = 0) →
    Tendsto (fun j => (ν j {τ (m + 1) j}).toReal /
        (2 * π * prob.cardyV (c j / 12) (τ (m + 1) j) * ((τ (m + 2) j - τ m j) / 2))) atTop
      (𝓝 (airyNodeWeight (m + 1) / ((airyNode m - airyNode (m + 2)) / 2)))) ∧
  Tendsto (fun m : ℕ => airyNodeWeight (m + 1) / ((airyNode m - airyNode (m + 2)) / 2)) atTop
    (𝓝 1) ∧
  (∀ i : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
    (∀ k, k ≠ i → 2 * r ≤ |airyNode k - airyNode i|) → ∀ᶠ j in atTop,
      ν j (uAiry (c j) ⁻¹' Icc (airyNode i - r) (airyNode i + r) ∩ Ioi 0) ≠ ∞ ∧
      0 < (ν j (uAiry (c j) ⁻¹' Icc (airyNode i - r) (airyNode i + r) ∩ Ioi 0)).toReal ∧
      |Real.log (ν j (uAiry (c j) ⁻¹' Icc (airyNode i - r) (airyNode i + r) ∩ Ioi 0)).toReal -
          (2 / 3 * Real.arsinh 1 * c j +
            2 * π * |airyNode i| / (3 * betaTip) * (c j) ^ ((1 : ℝ) / 3))| ≤
        K * (r * (c j) ^ ((1 : ℝ) / 3) + Real.log (c j))) ∧
  (∀ {ε : ℝ}, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop,
      ν j (uAiry (c j) ⁻¹' Icc (airyNode 0 - r) (airyNode 0 + r) ∩ Ioi 0) ≠ ∞ ∧
      0 < (ν j (uAiry (c j) ⁻¹' Icc (airyNode 0 - r) (airyNode 0 + r) ∩ Ioi 0)).toReal ∧
      |Real.log (ν j (uAiry (c j) ⁻¹' Icc (airyNode 0 - r) (airyNode 0 + r) ∩ Ioi 0)).toReal -
          (2 / 3 * Real.arsinh 1 * c j +
            2 * π * |airyNode 0| / (3 * betaTip) * (c j) ^ ((1 : ℝ) / 3))| ≤
        ε * (c j) ^ ((1 : ℝ) / 3)) ∧
  ((0.1183255 : ℝ) < cStar ∧ cStar < 0.1183265)

/-- **Corollary `sr:cor`** for measures whose spectral measures `μ_j` are locally finite and converge
vaguely to the Airy measure `μ_A` (the conclusion of Theorem `Σ`, `SigmaConclusion` component 5): every clause
of `SrCorConclusion`. -/
theorem srCor_of_vague {prob : FixedWeightProblem} {c : ℕ → ℝ} {ν : ℕ → Measure ℝ}
    (hct : Tendsto c atTop atTop) (hcpos : ∀ j, 0 < c j)
    (hshift : ∀ j, prob.totalShift ≤ c j / 12)
    (hloc : ∀ j, IsLocallyFiniteMeasure (spectralMeasure prob (c j) (ν j)))
    (hν : IsVagueLimit atTop (fun j => spectralMeasure prob (c j) (ν j)) airyMeasure) :
    SrCorConclusion prob c ν := by
  have := hloc
  refine ⟨fun i r hr hsep => ⟨cluster_mass_tendsto hct hcpos hshift hν i hr hsep,
      cluster_mass_tendsto_open hct hcpos hshift hν i hr hsep⟩, ?_, ?_, ?_, ?_,
    node_ratio_tendsto, ?_, ?_, cStar_decimal⟩
  · intro i r hr ε hε
    filter_upwards [cluster_position_linear hct hcpos i hr hε] with j hj t ht h
    rw [← cStar_mul_abs_airyNode i]
    exact hj t ht h
  · intro K hK δ hδ r hr
    exact heavy_atom_near_node hν hK hδ hr
  · intro ρ hρ
    exact cluster_barycentre_diff_tendsto hct hcpos hshift hν hρ
  · intro m r hr hsep τ hsingle
    exact single_level_ratio hct hcpos hshift hν m hr hsep τ hsingle
  · intro i
    obtain ⟨K, hK0, hK⟩ := log_degeneracy_asymp prob i
    exact ⟨K, hK0, fun r hr hr1 hsep => hK c ν hct hcpos hshift hloc hν r hr hr1 hsep⟩
  · intro ε hε
    exact log_degeneracy_first_o prob hct hcpos hshift hloc hν hε

/-- info: 'FormalResearch.ModularBootstrap.Upper.Rigidity.srCor_of_vague' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms srCor_of_vague

end FormalResearch.ModularBootstrap.Upper.Rigidity
