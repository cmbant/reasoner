module

public import FormalResearch.ModularBootstrap.Upper.FiniteReal.Diagonal

/-!
# The sharp vacuum limit (`ut:Vac`)

`g_{w,vac} / F_{f,r} → -2π C_{f,r} ∫ W_{f,r} du` (uniformly on compact families, and along `c`-dependent designs
`D c → d₀`), from the integral limit and the exact vacuum identity `∫ Ψ_g du = -g_vac / (2π)`.  At `r = 0` this is
`g_vac / FK_c^{(f)} → π C_*^{(f)} |∫ W^{(f)}|` when `∫ W^{(f)} < 0`.  All results are proved unconditionally.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Upper.FiniteReal

open FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Upper.Window FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Design FormalResearch.ModularBootstrap.Upper.Membership
open FormalResearch.ModularBootstrap.Upper.Hankel FormalResearch.ModularBootstrap.Upper.Rigidity
open FormalResearch.ModularBootstrap.Upper.Positivity FormalResearch.ModularBootstrap.Upper.Assembly
open FormalResearch.ModularBootstrap.Upper.Window.Cardy FormalResearch.ModularBootstrap.Upper.Bump
open FormalResearch.ModularBootstrap.TwoLevel

/-- **Sharp vacuum limit (`ut:Vac`), uniform on compact families**: for every `ε > 0`, eventually for all `d ∈ 𝒦`,
`|g_vac / F_{f,r} + 2π C_{f,r} ∫ W_{f,r}| ≤ ε`. -/
theorem vacuum_limit_FR_unif (prob : FixedWeightProblem) {f r n : ℕ} (hfr : r + 2 ≤ 2 * f)
    {𝒦 : Set (FiniteRealDesign f r n)} (hK : FiniteRealDesign.IsCompactFamily 𝒦)
    (hA : ∀ d ∈ 𝒦, d.Adm) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in atTop, ∀ d ∈ 𝒦,
      |prob.gVac (c / 12) (frBumpG prob d c) / normF prob f r c -
        (-2 * π * normC f r * ∫ u, d.Wr u)| ≤ ε := by
  have hπ := Real.pi_pos
  filter_upwards [vacuum_integral_limit_FR prob hfr hK hA (ε := ε / (2 * π)) (by positivity),
    eventually_gt_atTop (0 : ℝ)] with c hc hc0 d hd
  have hF := normF_pos prob f r hc0
  have h := hc d hd
  rw [integral_psiAiry_eq_neg_gVac prob hc0] at h
  have e : prob.gVac (c / 12) (frBumpG prob d c) / normF prob f r c - (-2 * π * normC f r * ∫ u, d.Wr u) =
      -(2 * π) * ((normF prob f r c)⁻¹ * (-prob.gVac (c / 12) (frBumpG prob d c) / (2 * π)) -
        normC f r * ∫ u, d.Wr u) := by
    field_simp
    ring
  rw [e, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * π)]
  calc 2 * π * |_| ≤ 2 * π * (ε / (2 * π)) := by gcongr
    _ = ε := by field_simp

/-- **Sharp vacuum limit for one design (`ut:Vac`)**:
`g_{w,vac} / F_{f,r} → -2π C_{f,r} ∫ W_{f,r} du`. -/
theorem vacuum_limit_FR (prob : FixedWeightProblem) {f r n : ℕ} (hfr : r + 2 ≤ 2 * f)
    (d : FiniteRealDesign f r n) (hd : d.Adm) :
    Tendsto (fun c => prob.gVac (c / 12) (frBumpG prob d c) / normF prob f r c) atTop
      (𝓝 (-2 * π * normC f r * ∫ u, d.Wr u)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [vacuum_limit_FR_unif prob hfr (FiniteRealDesign.isCompactFamily_singleton d)
    (fun d' h => by rw [Set.mem_singleton_iff] at h; exact h ▸ hd) (half_pos hε)] with c hc
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hc d (Set.mem_singleton d)) (half_lt_self hε)

/-- **Sharp vacuum limit along `c`-dependent designs `D c → d₀`**. -/
theorem vacuum_limit_FR_diag (prob : FixedWeightProblem) {f r n : ℕ} (hfr : r + 2 ≤ 2 * f)
    (d₀ : FiniteRealDesign f r n) (hd₀ : d₀.Adm) (D : ℝ → FiniteRealDesign f r n)
    (hD : Tendsto (fun c => FiniteRealDesign.toTuple (D c)) atTop (𝓝 (FiniteRealDesign.toTuple d₀))) :
    Tendsto (fun c => prob.gVac (c / 12) (frBumpG prob (D c) c) / normF prob f r c) atTop
      (𝓝 (-2 * π * normC f r * ∫ u, d₀.Wr u)) := by
  have hπ := Real.pi_pos
  obtain ⟨-, -, hI, -⟩ := proposition_V_diag prob hfr d₀ hd₀ D hD
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hI (ε / 2 / (2 * π)) (by positivity), eventually_gt_atTop (0 : ℝ)] with c h hc0
  have hF := normF_pos prob f r hc0
  rw [integral_psiAiry_eq_neg_gVac prob hc0] at h
  have e : prob.gVac (c / 12) (frBumpG prob (D c) c) / normF prob f r c -
      (-2 * π * normC f r * ∫ u, d₀.Wr u) =
      -(2 * π) * ((normF prob f r c)⁻¹ * (-prob.gVac (c / 12) (frBumpG prob (D c) c) / (2 * π)) -
        normC f r * ∫ u, d₀.Wr u) := by
    field_simp
    ring
  rw [Real.dist_eq, e, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * π)]
  calc 2 * π * |_| ≤ 2 * π * (ε / 2 / (2 * π)) := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- **`r = 0` form (`ut:Vac`)**: `g_{w,vac} / FK_c^{(f)} → π C_*^{(f)} |∫ W^{(f)}|` when `∫ W^{(f)} < 0`. -/
theorem vacuum_limit_FR_r0 (prob : FixedWeightProblem) {f n : ℕ} (hf : 1 ≤ f)
    (d : FiniteRealDesign f 0 n) (hd : d.Adm) (hneg : ∫ u, d.Wr u < 0) :
    Tendsto (fun c => prob.gVac (c / 12) (frBumpG prob d c) / FKc (qProb prob) f c) atTop
      (𝓝 (π * CStarF f * |∫ u, d.Wr u|)) := by
  have h := vacuum_limit_FR prob (show 0 + 2 ≤ 2 * f by omega) d hd
  have hF : ∀ c, normF prob f 0 c = FKc (qProb prob) f c := fun c => by unfold normF; simp
  have hC : normC f 0 = CStarF f / 2 := by unfold normC; simp
  simp only [hF, hC] at h
  rw [abs_of_neg hneg]
  convert h using 2
  ring

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.vacuum_limit_FR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vacuum_limit_FR

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.vacuum_limit_FR_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vacuum_limit_FR_unif

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.vacuum_limit_FR_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vacuum_limit_FR_diag

/-- info: 'FormalResearch.ModularBootstrap.Upper.FiniteReal.vacuum_limit_FR_r0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vacuum_limit_FR_r0

end FormalResearch.ModularBootstrap.Upper.FiniteReal
