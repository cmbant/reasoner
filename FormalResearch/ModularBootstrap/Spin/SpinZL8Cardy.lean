module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL7Band

/-!
# SPIN-Z Part L (L11, fifth module): the Cardy ratio of Theorem L.8

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, `spinnotes:L7`(3) (the paragraph
"Using `|dt/dũ| = s_a` and `s_a/(8a) = ξ_*/(β n^{2/3})` ... the density ratio to the normalizing weight
tends uniformly to one") and the "Cardy ratio" of the proof of Theorem L.8.

In the Airy coordinate `ũ` (`t = κ_* a - s_a ũ`, `dt = s_a dũ`) the `ν̃_V` slice measure at spin
`j = 2aΔ` has density `s_a g(t_L) g(t_R)` with `t_L = 2a(b² + Δ)`, `t_R = 2ab²` (`b = b_j(ũ)`),
while `H̃_j` carries the normalising weight `C_V/(β n^{2/3}) e^{12 a L_Δ(b)}`. `cardyRatio` is the
ratio of the two. It has the closed form `cardyRatio_eq`
`ξ_*² / (1 - e^{-4π ξ_*})² · F_a(b_L) F_a(b) / (b b_L)`, `b_L = √(b² + Δ)`,
`F_a(b) = (1 - e^{-4π b (a - √(a(a-2)))})(1 - e^{-4π b (a + √(a(a-2)))})`, and
`cardyRatio_tendsto`: it tends to `1` as `a → ∞`, `Δ → 0`, `b → ξ_*`, jointly
(`cardyRatio_close` is the `ε`-form uniform over `|Δ|, |b - ξ_*| ≤ δ`, `a ≥ a₀`).
-/

@[expose] public section

open Real Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-- **The Cardy ratio** `s_a g(t_L) g(t_R) / (C_V/(β (12a)^{2/3}) · e^{12 a L_Δ(b)})` with
`t_L = 2a(b² + Δ)`, `t_R = 2ab²`: the density of `ν̃_V` in the Airy coordinate over the normalising
weight of `H̃_j`. -/
noncomputable def cardyRatio (a Δ b : ℝ) : ℝ :=
  airyScale a * nuTildeG a (2 * a * (b ^ 2 + Δ)) * nuTildeG a (2 * a * b ^ 2) /
    (airyPrefactor a * Real.exp (12 * a * spinL Δ b))

/-- The `a`-dependent factor `F_a(b)` of `g(2ab²) = e^{4πab} F_a(b) / (2√(2a) b)`. -/
noncomputable def cardyF (a b : ℝ) : ℝ :=
  (1 - Real.exp (-(4 * π * b * (a - Real.sqrt (a * (a - 2)))))) *
    (1 - Real.exp (-(4 * π * b * (a + Real.sqrt (a * (a - 2))))))

lemma airyPrefactor_eq {a : ℝ} (ha : 0 < a) :
    airyPrefactor a = (airyScale a / (8 * a)) * ((1 - Real.exp (-4 * π * xiStar)) ^ 2 / xiStar ^ 2) := by
  have hξ := xiStar_pos
  have hscale : airyScale a / (8 * a) = xiStar / (betaTip * (12 * a) ^ (2 / 3 : ℝ)) := by
    have h := airyScale_div_four_a ha
    calc airyScale a / (8 * a) = (airyScale a / (4 * a)) / 2 := by ring
      _ = (2 * xiStar / (betaTip * (12 * a) ^ (2 / 3 : ℝ))) / 2 := by rw [h]
      _ = xiStar / (betaTip * (12 * a) ^ (2 / 3 : ℝ)) := by ring
  unfold airyPrefactor airyCV
  rw [hscale]
  have h12ne : (12 * a) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  field_simp [hξ.ne', betaTip_pos.ne', h12ne]

/-- **Closed form of the Cardy ratio.** -/
theorem cardyRatio_eq {a Δ b : ℝ} (ha : 2 ≤ a) (hb : 0 < b) (hbL : 0 < b ^ 2 + Δ) :
    cardyRatio a Δ b = xiStar ^ 2 / (1 - Real.exp (-4 * π * xiStar)) ^ 2 *
      (cardyF a (Real.sqrt (b ^ 2 + Δ)) * cardyF a b / (b * Real.sqrt (b ^ 2 + Δ))) := by
  have ha0 : 0 < a := by linarith
  have hξ := xiStar_pos
  have hπ := Real.pi_pos
  set bL : ℝ := Real.sqrt (b ^ 2 + Δ) with hbLdef
  have hbL0 : 0 < bL := Real.sqrt_pos.2 hbL
  have hbLsq : bL ^ 2 = b ^ 2 + Δ := Real.sq_sqrt hbL.le
  have hgL : nuTildeG a (2 * a * (b ^ 2 + Δ)) = (Real.exp (4 * π * a * bL) / (2 * Real.sqrt (2 * a) * bL)) *
      cardyF a bL := by
    rw [← hbLsq, nuTildeG_two_mul_sq_eq ha hbL0]; unfold cardyF; ring
  have hgR : nuTildeG a (2 * a * b ^ 2) = (Real.exp (4 * π * a * b) / (2 * Real.sqrt (2 * a) * b)) *
      cardyF a b := by
    rw [nuTildeG_two_mul_sq_eq ha hb]; unfold cardyF; ring
  have hexp : 12 * a * spinL Δ b = 4 * π * a * bL + 4 * π * a * b := by
    unfold spinL; rw [abs_of_pos hb, ← hbLdef]; ring
  have hsq2 : Real.sqrt (2 * a) ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  have hs2 : 0 < Real.sqrt (2 * a) := Real.sqrt_pos.2 (by positivity)
  have hsa : 0 < airyScale a := airyScale_pos ha0
  have hK : 0 < 1 - Real.exp (-4 * π * xiStar) := by
    have : Real.exp (-4 * π * xiStar) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  unfold cardyRatio
  rw [hgL, hgR, hexp, airyPrefactor_eq ha0, Real.exp_add]
  have hE1 := Real.exp_pos (4 * π * a * bL)
  have hE2 := Real.exp_pos (4 * π * a * b)
  have e1 : Real.exp (4 * π * a * bL) * Real.exp (4 * π * a * b) ≠ 0 := by positivity
  field_simp
  have hsq2' : Real.sqrt (a * 2) ^ 2 = a * 2 := Real.sq_sqrt (by positivity)
  rw [hsq2']
  ring

/-! ### The limit -/

lemma tendsto_dminus : Tendsto (fun a : ℝ => a - Real.sqrt (a * (a - 2))) atTop (𝓝 1) := by
  have hup : Tendsto (fun a : ℝ => 1 + (a - 1)⁻¹) atTop (𝓝 1) := by
    have h0 : Tendsto (fun a : ℝ => a - 1) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right (atTop : Filter ℝ) (-1)
        (tendsto_id : Tendsto (fun a : ℝ => a) atTop atTop)
    simpa using (tendsto_inv_atTop_zero.comp h0).const_add (1 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with a ha
    have hr : Real.sqrt (a * (a - 2)) ≤ a - 1 := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ a - 1)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with a ha
    have hr0 := Real.sqrt_nonneg (a * (a - 2))
    have hr2 : Real.sqrt (a * (a - 2)) ^ 2 = a * (a - 2) := Real.sq_sqrt (by nlinarith)
    have hr : Real.sqrt (a * (a - 2)) ≤ a - 1 := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ a - 1)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have ha1 : 0 < a - 1 := by linarith
    rw [show 1 + (a - 1)⁻¹ = a / (a - 1) by field_simp; ring, le_div_iff₀ ha1]
    nlinarith

lemma tendsto_dplus : Tendsto (fun a : ℝ => a + Real.sqrt (a * (a - 2))) atTop atTop :=
  tendsto_atTop_mono (fun a => by simp only [id]; linarith [Real.sqrt_nonneg (a * (a - 2))]) tendsto_id

/-- `F_a(b) → 1 - e^{-4π ξ}` as `a → ∞`, `b → ξ`, along any filter. -/
lemma tendsto_cardyF {ι : Type*} {l : Filter ι} {A B : ι → ℝ} (hA : Tendsto A l atTop)
    {ξ : ℝ} (hξ : 0 < ξ) (hB : Tendsto B l (𝓝 ξ)) :
    Tendsto (fun p => cardyF (A p) (B p)) l (𝓝 (1 - Real.exp (-(4 * π * ξ)))) := by
  have hπ := Real.pi_pos
  have h1 : Tendsto (fun p => 4 * π * B p * (A p - Real.sqrt (A p * (A p - 2)))) l (𝓝 (4 * π * ξ * 1)) :=
    (hB.const_mul (4 * π)).mul (tendsto_dminus.comp hA)
  have h2' : Tendsto (fun p => (A p + Real.sqrt (A p * (A p - 2))) * (4 * π * B p)) l atTop :=
    Filter.Tendsto.atTop_mul_pos (by positivity : 0 < 4 * π * ξ) (tendsto_dplus.comp hA)
      (hB.const_mul (4 * π))
  have h2 : Tendsto (fun p => 4 * π * B p * (A p + Real.sqrt (A p * (A p - 2)))) l atTop :=
    h2'.congr fun p => by ring
  have e1 : Tendsto (fun p => Real.exp (-(4 * π * B p * (A p - Real.sqrt (A p * (A p - 2))))))
      l (𝓝 (Real.exp (-(4 * π * ξ)))) := by
    have h1' : Tendsto (fun p => -(4 * π * B p * (A p - Real.sqrt (A p * (A p - 2)))))
        l (𝓝 (-(4 * π * ξ))) := by simpa using h1.neg
    exact (Real.continuous_exp.tendsto _).comp h1'
  have e2 : Tendsto (fun p => Real.exp (-(4 * π * B p * (A p + Real.sqrt (A p * (A p - 2))))))
      l (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h2)
  have := (tendsto_const_nhds (x := (1 : ℝ)).sub e1).mul (tendsto_const_nhds (x := (1 : ℝ)).sub e2)
  simpa [cardyF] using this

/-- **The Cardy ratio tends to one** (`spinnotes:L7`(3), `spinnotes:L8`): jointly as `a → ∞`,
`Δ → 0`, `b → ξ_*`. -/
theorem cardyRatio_tendsto :
    Tendsto (fun p : ℝ × ℝ × ℝ => cardyRatio p.1 p.2.1 p.2.2) (atTop ×ˢ (𝓝 0 ×ˢ 𝓝 xiStar)) (𝓝 1) := by
  have hξ := xiStar_pos
  set l : Filter (ℝ × ℝ × ℝ) := atTop ×ˢ (𝓝 0 ×ˢ 𝓝 xiStar) with hl
  have hA : Tendsto (fun p : ℝ × ℝ × ℝ => p.1) l atTop := tendsto_fst
  have hΔ : Tendsto (fun p : ℝ × ℝ × ℝ => p.2.1) l (𝓝 0) := tendsto_fst.comp tendsto_snd
  have hB : Tendsto (fun p : ℝ × ℝ × ℝ => p.2.2) l (𝓝 xiStar) := tendsto_snd.comp tendsto_snd
  have hBL : Tendsto (fun p : ℝ × ℝ × ℝ => Real.sqrt (p.2.2 ^ 2 + p.2.1)) l (𝓝 xiStar) := by
    have h' : Tendsto (fun p : ℝ × ℝ × ℝ => p.2.2 ^ 2 + p.2.1) l (𝓝 (xiStar ^ 2)) := by
      simpa using (hB.pow 2).add hΔ
    have := (Real.continuous_sqrt.tendsto (xiStar ^ 2)).comp h'
    rw [Real.sqrt_sq hξ.le] at this
    exact this
  have hF := tendsto_cardyF hA hξ hB
  have hFL := tendsto_cardyF hA hξ hBL
  set K : ℝ := 1 - Real.exp (-(4 * π * xiStar)) with hK
  have hK0 : 0 < K := by
    have : Real.exp (-(4 * π * xiStar)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    linarith
  have hlim := (tendsto_const_nhds (x := xiStar ^ 2 / (1 - Real.exp (-4 * π * xiStar)) ^ 2)).mul
    ((hFL.mul hF).div (hB.mul hBL) (by positivity))
  have hval : xiStar ^ 2 / (1 - Real.exp (-4 * π * xiStar)) ^ 2 * (K * K / (xiStar * xiStar)) = 1 := by
    have : 1 - Real.exp (-4 * π * xiStar) = K := by rw [hK]; ring_nf
    rw [this]; field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  have h1 : ∀ᶠ p : ℝ × ℝ × ℝ in l, 2 ≤ p.1 := hA.eventually_ge_atTop 2
  have h2 : ∀ᶠ p : ℝ × ℝ × ℝ in l, 0 < p.2.2 := hB.eventually (lt_mem_nhds hξ)
  have h3 : ∀ᶠ p : ℝ × ℝ × ℝ in l, 0 < p.2.2 ^ 2 + p.2.1 :=
    ((hB.pow 2).add hΔ).eventually (lt_mem_nhds (by simpa using pow_pos hξ 2))
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
  exact (cardyRatio_eq hp1 hp2 hp3).symm

/-- **`ε`-form of the Cardy ratio limit**: for every `ε > 0` there are `δ > 0` and `a₀` with
`|cardyRatio a Δ b - 1| ≤ ε` whenever `a ≥ a₀`, `|Δ| ≤ δ`, `|b - ξ_*| ≤ δ`. -/
theorem cardyRatio_close {ε : ℝ} (hε : 0 < ε) :
    ∃ δ a₀ : ℝ, 0 < δ ∧ ∀ a : ℝ, a₀ ≤ a → ∀ Δ b : ℝ, |Δ| ≤ δ → |b - xiStar| ≤ δ →
      |cardyRatio a Δ b - 1| ≤ ε := by
  have h := (Metric.tendsto_nhds.1 cardyRatio_tendsto) ε hε
  rw [Filter.eventually_prod_iff] at h
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := h
  obtain ⟨a₀, ha₀⟩ := Filter.eventually_atTop.1 hpa
  rw [Filter.eventually_prod_iff] at hpb
  obtain ⟨pΔ, hpΔ, pb', hpb', hΔb⟩ := hpb
  obtain ⟨δ₁, hδ₁, hδ₁s⟩ := Metric.eventually_nhds_iff.1 hpΔ
  obtain ⟨δ₂, hδ₂, hδ₂s⟩ := Metric.eventually_nhds_iff.1 hpb'
  refine ⟨min δ₁ δ₂ / 2, a₀, by positivity, fun a ha Δ b hΔ hb => ?_⟩
  have hd := hab (ha₀ a ha) (y := (Δ, b)) (hΔb (hδ₁s (by
      rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt hΔ (by linarith [min_le_left δ₁ δ₂, lt_min hδ₁ hδ₂])))
    (hδ₂s (by
      rw [Real.dist_eq]; exact lt_of_le_of_lt hb (by linarith [min_le_right δ₁ δ₂, lt_min hδ₁ hδ₂]))))
  rw [Real.dist_eq] at hd
  exact hd.le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.cardyRatio_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cardyRatio_tendsto

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.cardyRatio_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cardyRatio_close

end FormalResearch.ModularBootstrap.Spin.SpinZ
