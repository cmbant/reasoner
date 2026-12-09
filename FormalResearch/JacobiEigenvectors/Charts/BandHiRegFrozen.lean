module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Setting.JacobiFamily
public import FormalResearch.JacobiEigenvectors.Charts.BandHiRegCore
public import FormalResearch.JacobiEigenvectors.TheoremA.Geometry
public import FormalResearch.JacobiEigenvectors.TheoremA.StepZeroCore
public import FormalResearch.JacobiEigenvectors.TheoremB.NegColumns

/-!
# Paper J, `SoftPhaseInputs.bandHi_reg`: `X_s^+(t)` is `C^k` in `t`, uniformly on a compact `K` (upper and lower edge)

Source: Paper J `app_thmA.tex`, `thm:smo-BSr`, "Soft windows": "`X_s^+(t)` is `C^p` in `t` (a nondegenerate maximum)".

* `contDiffOn_Xsp_param_uniform`: for compact `K`, `(H1)`--`(H3)` on `K` at `t = 0` for symbols `A0, B0` and `C^{k+1}` jets `A0, A1, B0, B1` (`JetReg`, i.e. jointly continuous
  derivatives in `mu`), there is one `t1 > 0` such that for every `mu in K` and `t0 <= t1`, `t -> X_s^+(A0 + t A1, B0 + t B1)` is `C^k` on `[-t0, t0]`.  Uniformity in `mu` comes from
  `HypMorse.hyp_uniform` (the (H1)/(H3) of the frozen symbols for `|t| < t0'`, all `mu in K`); the smoothness is `contDiffAt_Xsp_param`.
* `bandHi_contDiffOn_frozen`: the `frozenFamily T Kidx` and `negFamily (frozenFamily T Kidx)` band ends, from `FrozenReg T K Kidx r`, `k + 1 <= r`.
* `bandHi_contDiffOn_of_stdDM`: the form `SoftPhaseInputs.bandHi_reg` asks (`k = 2M+1`, `Kidx = (M+1)/2`), from `StdDM`.

Hypotheses: `IsCompact K`, `HypOn T K` ((H1)--(H3) at `t = 0`), regularity `C^{k+1}` of `G_0, G_1, B_0, B_1` (the jets `0, 1` of `FrozenReg`, which carry the regularity `r`).
Whether `FrozenReg`'s `r` covers `k + 1` is `k + 1 <= r`, automatic for `k = 2M+1`, `Kidx = (M+1)/2` (`regBudget`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology FormalResearch.JacobiEigenvectors.Setting

/-- **Uniform smoothness of `X_s^+` in the freezing parameter** (symbols `A0 + t A1`, `B0 + t B1`, compact `K`). -/
theorem contDiffOn_Xsp_param_uniform {Par : Type*} [TopologicalSpace Par] {K : Set Par} {L g : ℝ} (hL : 0 < L)
    (hK : IsCompact K) (A0 A1 B0 B1 : Par → ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hA0 : JetReg A0 K L (k + 1)) (hA1 : JetReg A1 K L (k + 1)) (hB0 : JetReg B0 K L (k + 1))
    (hB1 : JetReg B1 K L (k + 1)) (hHyp : ∀ μ ∈ K, Hyp L (A0 μ) (B0 μ) g) :
    ∃ t1 : ℝ, 0 < t1 ∧ ∀ μ ∈ K, ∀ t0 : ℝ, t0 ≤ t1 →
      ContDiffOn ℝ (k : WithTop ℕ∞)
        (fun t => Xsp L (fun u => A0 μ u + t * A1 μ u) (fun u => B0 μ u + t * B1 μ u)) (Icc (-t0) t0) := by
  have h2 : (2 : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : 2 ≤ k + 1)
  obtain ⟨t0, ht0, hT⟩ := TheoremA.HypMorse.hyp_uniform hL hK A0 A1 B0 B1
    (fun μ hμ => ⟨(hA0.1 μ hμ).of_le h2, (hA1.1 μ hμ).of_le h2, (hB0.1 μ hμ).of_le h2, (hB1.1 μ hμ).of_le h2⟩)
    (fun i hi => ⟨hA0.2 i (by omega), hA1.2 i (by omega), hB0.2 i (by omega), hB1.2 i (by omega)⟩) hHyp
  refine ⟨t0 / 2, by positivity, fun μ hμ t0' ht0' => ?_⟩
  have hpt := contDiffAt_Xsp_param (L := L) hk (hA0.1 μ hμ) (hA1.1 μ hμ) (hB0.1 μ hμ) (hB1.1 μ hμ)
    (g := g / 2) (t0 := t0) (fun s hs => hT s hs μ hμ)
  intro t ht
  exact (hpt t ⟨by linarith [ht.1], by linarith [ht.2]⟩).contDiffWithinAt

/-- `(frozenFamily T Kidx).bandHi (mu, t) = X_s^+(G_0 + t G_1, B_0 + t B_1)`. -/
lemma frozen_bandHi_eq_Xsp {Par : Type*} (T : SymbolFamily Par) (Kidx : ℕ) (μ : Par) (t : ℝ) :
    (frozenFamily T Kidx).bandHi (μ, t) =
      Xsp T.L (fun u => T.G 0 μ u + t * T.G 1 μ u) (fun u => T.B 0 μ u + t * T.B 1 μ u) := by
  simp [SymbolFamily.bandHi, frozenFamily]

/-- `(negFamily (frozenFamily T Kidx)).bandHi (mu, t) = X_s^+(G_0 + t G_1, (-B_0) + t (-B_1))`. -/
lemma negFrozen_bandHi_eq_Xsp {Par : Type*} (T : SymbolFamily Par) (Kidx : ℕ) (μ : Par) (t : ℝ) :
    (negFamily (frozenFamily T Kidx)).bandHi (μ, t) =
      Xsp T.L (fun u => T.G 0 μ u + t * T.G 1 μ u) (fun u => -T.B 0 μ u + t * -T.B 1 μ u) := by
  simp only [SymbolFamily.bandHi, negFamily, frozenFamily]
  simp only [true_and, Nat.zero_le, zero_add, ite_true]
  congr 1
  funext u
  ring

/-- **`SoftPhaseInputs.bandHi_reg`, both edges, uniform `t1`**: for compact `K`, `(H1)`--`(H3)` on `K`, and `FrozenReg T K Kidx r` with `k + 1 <= r` (`k >= 1`), there is `t1 > 0`
such that for `mu in K` and `t0 <= t1`, `t -> X_s^+(mu, t)` of `frozenFamily T Kidx` and of `negFamily (frozenFamily T Kidx)` are both `C^k` on `[-t0, t0]`. -/
theorem bandHi_contDiffOn_frozen {Par : Type*} [TopologicalSpace Par] (T : SymbolFamily Par) {K : Set Par}
    (hK : IsCompact K) (hH : HypOn T K) {Kidx r k : ℕ} (hk : 1 ≤ k) (hr : k + 1 ≤ r)
    (hR : FrozenReg T K Kidx r) :
    ∃ t1 : ℝ, 0 < t1 ∧ ∀ μ ∈ K, ∀ t0 : ℝ, t0 ≤ t1 →
      ContDiffOn ℝ (k : WithTop ℕ∞) (fun t => (frozenFamily T Kidx).bandHi (μ, t)) (Icc (-t0) t0) ∧
      ContDiffOn ℝ (k : WithTop ℕ∞) (fun t => (negFamily (frozenFamily T Kidx)).bandHi (μ, t)) (Icc (-t0) t0) := by
  obtain ⟨g, hg⟩ := hH
  have hreg := hR.reg 0 (Nat.zero_le _)
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.zero_add] at hreg
  obtain ⟨hG0, hB0, hG1, hB1⟩ := hreg
  have hG0' := TheoremA.JetReg.mono hG0 hr
  have hB0' := TheoremA.JetReg.mono hB0 hr
  have hG1' := TheoremA.JetReg.mono hG1 hr
  have hB1' := TheoremA.JetReg.mono hB1 hr
  obtain ⟨t1, ht1, h1⟩ := contDiffOn_Xsp_param_uniform T.L_pos hK (fun μ => T.G 0 μ) (fun μ => T.G 1 μ)
    (fun μ => T.B 0 μ) (fun μ => T.B 1 μ) hk hG0' hG1' hB0' hB1' hg
  obtain ⟨t2, ht2, h2⟩ := contDiffOn_Xsp_param_uniform T.L_pos hK (fun μ => T.G 0 μ) (fun μ => T.G 1 μ)
    (fun μ u => -T.B 0 μ u) (fun μ u => -T.B 1 μ u) hk hG0' hG1' (TheoremB.jetReg_neg hB0') (TheoremB.jetReg_neg hB1')
    (fun μ hμ => TheoremB.hyp_neg (hg μ hμ))
  refine ⟨min t1 t2, lt_min ht1 ht2, fun μ hμ t0 ht0 => ⟨?_, ?_⟩⟩
  · have := h1 μ hμ t0 (ht0.trans (min_le_left _ _))
    exact this.congr (fun t _ => frozen_bandHi_eq_Xsp T Kidx μ t)
  · have := h2 μ hμ t0 (ht0.trans (min_le_right _ _))
    exact this.congr (fun t _ => negFrozen_bandHi_eq_Xsp T Kidx μ t)

/-- **`SoftPhaseInputs.bandHi_reg` from `StdDM`** with `Kidx = (M + 1) / 2`: `X_s^+(mu, t)` is `C^{2M+1}` on `[-t0, t0]` for `t0 <= t1`, `mu in K`, at both edges (the form of the structure field,
for the `frozenFamily T Kidx` and `negFamily (frozenFamily T Kidx)`). -/
theorem bandHi_contDiffOn_of_stdDM {Par : Type*} [TopologicalSpace Par] (T : SymbolFamily Par) {K : Set Par}
    (hK : IsCompact K) (hH : HypOn T K) {Kidx M : ℕ} (hKidx : Kidx = (M + 1) / 2) (hD : StdDM T K Kidx) :
    ∃ t1 : ℝ, 0 < t1 ∧ ∀ μ ∈ K, ∀ t0 : ℝ, t0 ≤ t1 →
      ContDiffOn ℝ ((2 * M + 1 : ℕ) : WithTop ℕ∞) (fun t => (frozenFamily T Kidx).bandHi (μ, t)) (Icc (-t0) t0) ∧
      ContDiffOn ℝ ((2 * M + 1 : ℕ) : WithTop ℕ∞) (fun t => (negFamily (frozenFamily T Kidx)).bandHi (μ, t))
        (Icc (-t0) t0) := by
  obtain ⟨r, hR⟩ := hD.frozen
  have hbud := hR.budget
  unfold regBudget at hbud
  exact bandHi_contDiffOn_frozen T hK hH (k := 2 * M + 1) (by omega) (by omega) hR

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.contDiffOn_Xsp_param_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.Charts.contDiffOn_Xsp_param_uniform

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.bandHi_contDiffOn_frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.Charts.bandHi_contDiffOn_frozen

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.bandHi_contDiffOn_of_stdDM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.Charts.bandHi_contDiffOn_of_stdDM

end FormalResearch.JacobiEigenvectors.Charts
