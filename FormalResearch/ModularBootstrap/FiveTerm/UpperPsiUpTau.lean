module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperPsiUp
public import FormalResearch.ModularBootstrap.FiveTerm.LangerExpansion

/-!
# `ψ^up_δ(a)` against the tip-chart shift `Ψ_δ(τ)` of `psiDelta` (C11 (2), `cts:regI-vdC`; `E4`)

With `K = 2^{2/3} β_tip`, `τ(a) = -a/K` (`= tauPhase x'(a)`, `virV_saddle_real`) one has, for `a < 0` small,

`ψ^up_δ(a) = -K Ψ_δ(τ(a))`,

so that `â = a + c'^{-1} ψ^up_δ(a) = -K (τ + c'^{-1} Ψ_δ(τ)) = -K τ̂`: the shifted CFU parameter of the TeX is the shifted tip
coordinate `τ̂ = τ + c'^{-1}Ψ_δ(τ)` of `UpperDesign.tauHat`, rescaled by `-K` (and `-K τ̂ = -2^{2/3} c'^{-2/3} κ σ̂`, i.e. the Airy
argument `û = -κ σ̂` of `E4`).  The key constant identity is `K^{3/2} = 3π k_tip` (`betaTip_eq_rpow`).
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Saddle

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip
open FormalResearch.ModularBootstrap.Upper.Ramped

/-- `K √K = 3π k_tip` for `K = 2^{2/3} β_tip`. -/
lemma tipScale_mul_sqrt : (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip * √((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip) = 3 * π * kTip := by
  have hk := kTip_pos
  have hA : 0 < 3 * π / 2 * kTip := by positivity
  have hb := betaTip_eq_rpow
  have h2 : √((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip) = (2 : ℝ) ^ (1 / 3 : ℝ) * √betaTip := by
    rw [Real.sqrt_mul (by positivity)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h3 : betaTip * √betaTip = 3 * π / 2 * kTip := by
    rw [Real.sqrt_eq_rpow, hb, ← Real.rpow_mul hA.le, ← Real.rpow_add hA]
    norm_num
  have h4 : (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  rw [h2]
  calc (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip * ((2 : ℝ) ^ (1 / 3 : ℝ) * √betaTip)
      = ((2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ)) * (betaTip * √betaTip) := by ring
    _ = 3 * π * kTip := by rw [h4, h3]; ring

/-- **`ψ^up_δ(a) = -K Ψ_δ(τ(a))`** (`K = 2^{2/3} β_tip`, `τ(a) = -a/K`): the saddle-linear phase is the rescaled tip-chart
shift of `psiDelta`.  Class: proved (`a < 0` small, `δ` arbitrary). -/
theorem psiUp_eq_psiDelta : ∃ a₁ : ℝ, 0 < a₁ ∧ ∀ δ a : ℝ, -a₁ < a → a < 0 →
    psiUp δ a = -((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip) *
      psiDelta δ (-a / ((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip)) := by
  obtain ⟨Y, hY, hev⟩ := saddle_phase_data
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.mp (hev.and virV_saddle_real)
  refine ⟨ε, hε, fun δ a haε ha => ?_⟩
  have hsa : dist a 0 < ε := by rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨haε, by linarith⟩
  obtain ⟨h1, h2⟩ := H hsa
  obtain ⟨v, hv0, hx, -, -⟩ := h1 ha
  obtain ⟨-, -, -, htau⟩ := h2 ha
  set K : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip with hK
  have hKpos : 0 < K := by have := betaTip_pos; positivity
  set x : ℝ := (virXPrime (a : ℂ)).re with hxdef
  have hxξ : xiStar < x := by
    rw [hx, ← edgeF_zero]; exact edgeF_strictMonoOn le_rfl hv0.le hv0
  have hτ : tauPhase x = -a / K := htau
  have hτpos : 0 < -a / K := div_pos (by linarith) hKpos
  have hlt : langerTau x = -a / K := by rw [langerTau_eq_tauPhase hxξ.le, hτ]
  have hinv : langerTauInv (-a / K) = x := by rw [← hlt]; exact langerTauInv_langerTau hxξ.le
  have hpsi : psiDelta δ (-a / K) = dphi δ x / (3 * π * kTip * √(-a / K)) := by
    unfold psiDelta
    simp only [hτpos, ↓reduceIte, hinv]
  rw [hpsi]
  have hKK : K * √K = 3 * π * kTip := tipScale_mul_sqrt
  have hsq : √(-a) = √K * √(-a / K) := by
    rw [← Real.sqrt_mul hKpos.le]; congr 1; field_simp
  have hs : 0 < √(-a / K) := Real.sqrt_pos.mpr hτpos
  have hsK : 0 < √K := Real.sqrt_pos.mpr hKpos
  unfold psiUp
  rw [hsq, ← hKK]
  field_simp
  rfl

/-- **`â = -K τ̂`** (`τ̂ = τ + c'^{-1} Ψ_δ(τ)`, as in `UpperDesign.tauHat`): for `a < 0` small and `c ≠ 0`,
`a + ψ^up_δ(a)/c = -K (τ + c⁻¹ Ψ_δ(τ))`, `τ = -a/K`.  Class: proved. -/
theorem hatA_eq_neg_scale_tauHat : ∃ a₁ : ℝ, 0 < a₁ ∧ ∀ δ a c : ℝ, c ≠ 0 → -a₁ < a → a < 0 →
    a + psiUp δ a / c = -((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip) *
      (-a / ((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip) +
        c⁻¹ * psiDelta δ (-a / ((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip))) := by
  obtain ⟨a₁, ha₁, H⟩ := psiUp_eq_psiDelta
  refine ⟨a₁, ha₁, fun δ a c hc haε ha => ?_⟩
  rw [H δ a haε ha]
  have hKpos : 0 < (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip := by have := betaTip_pos; positivity
  have hb : betaTip ≠ 0 := betaTip_pos.ne'
  field_simp
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.psiUp_eq_psiDelta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms psiUp_eq_psiDelta

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.hatA_eq_neg_scale_tauHat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hatA_eq_neg_scale_tauHat

end FormalResearch.ModularBootstrap.FiveTerm
