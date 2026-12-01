module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Near
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Decay
public import FormalResearch.ModularBootstrap.FiveTerm.UpperTipLink

/-!
# FIVE-U package E0: `theorem e0 : E0`

Clause (i) is `upperTip_E0_chart`; (ii) is `e0_extension` (the holomorphic candidate `psiHol`, glued with the signed `psiDelta` on both
sides of `τ = 0`); (iii) combines the near-tip Cauchy bounds (`near_bounds`, `τ ≤ ρ₀/4`) with the far bounds (`far_bounds`, `τ ≥ ρ₀/4`).
Class: proved.
-/

@[expose] public section

open Complex Metric Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE0
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped

lemma decay_combine {X τ T0 a Bn K : ℝ} (hT0 : 0 < T0) (ha : 0 ≤ a) (hτ0 : 0 < τ) (hBn : 0 ≤ Bn) (hK : 0 ≤ K)
    (hn : τ ≤ T0 → |X| ≤ Bn) (hf : T0 ≤ τ → |X| ≤ K * τ ^ (-a)) :
    |X| ≤ (Bn * (1 + T0) ^ a + K * (1 + 1 / T0) ^ a) * (1 + τ) ^ (-a) := by
  have h1 : 0 < 1 + τ := by linarith
  have hp : 0 ≤ (1 + τ) ^ (-a) := Real.rpow_nonneg h1.le _
  have hpa : 0 ≤ (1 + T0) ^ a := Real.rpow_nonneg (by linarith) _
  have hpb : 0 ≤ (1 + 1 / T0) ^ a := Real.rpow_nonneg (by positivity) _
  rcases le_total τ T0 with hle | hge
  · have h2 : (1 + T0) ^ (-a) ≤ (1 + τ) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos h1 (by linarith) (by linarith)
    have h3 : (1 + T0) ^ a * (1 + T0) ^ (-a) = 1 := by
      rw [← Real.rpow_add (by linarith)]; simp
    calc |X| ≤ Bn := hn hle
      _ = Bn * ((1 + T0) ^ a * (1 + T0) ^ (-a)) := by rw [h3, mul_one]
      _ ≤ Bn * ((1 + T0) ^ a * (1 + τ) ^ (-a)) := by gcongr
      _ = (Bn * (1 + T0) ^ a) * (1 + τ) ^ (-a) := by ring
      _ ≤ (Bn * (1 + T0) ^ a + K * (1 + 1 / T0) ^ a) * (1 + τ) ^ (-a) := by
        apply mul_le_mul_of_nonneg_right _ hp
        nlinarith [mul_nonneg hK hpb]
  · have hτT : 1 + τ ≤ (1 + 1 / T0) * τ := by
      have : 1 ≤ τ / T0 := by rw [le_div_iff₀ hT0]; linarith
      have : 1 / T0 * τ ≥ 1 := by rw [one_div, inv_mul_eq_div]; exact this
      nlinarith
    have h2 : ((1 + 1 / T0) * τ) ^ (-a) ≤ (1 + τ) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos h1 hτT (by linarith)
    have h3 : ((1 + 1 / T0) * τ) ^ (-a) = (1 + 1 / T0) ^ (-a) * τ ^ (-a) :=
      Real.mul_rpow (by positivity) hτ0.le
    have h4 : (1 + 1 / T0) ^ a * (1 + 1 / T0) ^ (-a) = 1 := by
      rw [← Real.rpow_add (by positivity)]; simp
    have hτa : τ ^ (-a) ≤ (1 + 1 / T0) ^ a * (1 + τ) ^ (-a) := by
      have : τ ^ (-a) = (1 + 1 / T0) ^ a * ((1 + 1 / T0) ^ (-a) * τ ^ (-a)) := by
        rw [← mul_assoc, h4, one_mul]
      rw [this]
      apply mul_le_mul_of_nonneg_left _ hpb
      rw [← h3]; exact h2
    calc |X| ≤ K * τ ^ (-a) := hf hge
      _ ≤ K * ((1 + 1 / T0) ^ a * (1 + τ) ^ (-a)) := mul_le_mul_of_nonneg_left hτa hK
      _ = (K * (1 + 1 / T0) ^ a) * (1 + τ) ^ (-a) := by ring
      _ ≤ (Bn * (1 + T0) ^ a + K * (1 + 1 / T0) ^ a) * (1 + τ) ^ (-a) := by
        apply mul_le_mul_of_nonneg_right _ hp
        nlinarith [mul_nonneg hBn hpa]

/-- **`E0`.**  (i) the tip chart `aOfX`; (ii) the holomorphic extension of `Ψ_δ` across `τ = 0` with `‖Ψ_c‖ ≤ C`, `‖Ψ_c'(0) - γ_0‖ ≤ C δ`;
(iii) the decay `|Ψ_δ^{(j)}(τ)| ≤ C (1+τ)^{-1/2-j}`, `τ > 0`, `j = 0, 1, 2`.  Class: proved. -/
theorem e0 : E0 := by
  refine ⟨upperTip_E0_chart, ?_⟩
  obtain ⟨ρ0, MY, ρ1, h, hρ1, hρ, hneg⟩ := good_radius
  have hMY := h.hMY
  have hC := tipC_pos
  have hρ0 := h.pos
  set T0 : ℝ := ρ0 / 4 with hT0
  have hT0p : 0 < T0 := by positivity
  obtain ⟨K, hK, hfar⟩ := far_bounds hT0p
  set B : ℝ := MY ^ (1 / 2 : ℝ) * (psiBase.Mout + 1) / tipC with hB
  set D : ℝ := MY ^ (1 / 2 : ℝ) / tipC / (ρ0 / 2) with hD
  have hD0 : 0 ≤ D := div_nonneg (div_nonneg (Real.rpow_nonneg hMY.le _) hC.le) (half_pos hρ0).le
  have hB0 : 0 ≤ B := div_nonneg (mul_nonneg (Real.rpow_nonneg hMY.le _) (by linarith [psiBase.hMout_nn])) hC.le
  set B1 : ℝ := B / T0 with hB1
  set B2 : ℝ := B / T0 / T0 with hB2
  have hB10 : 0 ≤ B1 := div_nonneg hB0 hT0p.le
  have hB20 : 0 ≤ B2 := div_nonneg hB10 hT0p.le
  set S0 : ℝ := B * (1 + T0) ^ (1 / 2 : ℝ) + K * (1 + 1 / T0) ^ (1 / 2 : ℝ) with hS0
  set S1 : ℝ := B1 * (1 + T0) ^ (3 / 2 : ℝ) + K * (1 + 1 / T0) ^ (3 / 2 : ℝ) with hS1
  set S2 : ℝ := B2 * (1 + T0) ^ (5 / 2 : ℝ) + K * (1 + 1 / T0) ^ (5 / 2 : ℝ) with hS2
  have hS0n : 0 ≤ S0 := by positivity
  have hS1n : 0 ≤ S1 := by positivity
  have hS2n : 0 ≤ S2 := by positivity
  refine ⟨ρ0, max B D + 1 + S0 + S1 + S2, hρ0, by positivity, fun δ hδ0 hδ4 => ?_⟩
  have hδ1 : δ < 1 := by linarith
  have hmaxpos : 0 ≤ max B D := le_trans hB0 (le_max_left _ _)
  refine ⟨⟨psiHol δ, psiHol_differentiableOn hδ0.le hδ1.le h, fun τ hτ => psiHol_trace hδ0 hδ1 h hρ hneg hτ,
    fun z hz => ?_, ?_⟩, fun τ hτ => ?_⟩
  · exact (psiHol_bound hδ0.le hδ1.le h (mem_ball_zero_iff.mp hz).le).trans
      ((le_max_left B D).trans (by linarith))
  · calc ‖deriv (psiHol δ) 0 - (gamma0 : ℂ)‖ ≤ D * δ := psiHol_deriv_close hδ0.le hδ1.le h
      _ ≤ (max B D + 1 + S0 + S1 + S2) * δ :=
        mul_le_mul_of_nonneg_right ((le_max_right B D).trans (by linarith)) hδ0.le
  · have hn := fun hτT : τ ≤ T0 => near_bounds hδ0 hδ1 h hτ hτT
    have c0 := decay_combine (X := psiDelta δ τ) (a := 1 / 2) hT0p (by norm_num) hτ hB0 hK.le
      (fun hh => (hn hh).1) (fun hh => (hfar δ hδ0 hδ4 τ hh).1)
    have c1 := decay_combine (X := deriv (psiDelta δ) τ) (a := 3 / 2) hT0p (by norm_num) hτ hB10 hK.le
      (fun hh => (hn hh).2.1) (fun hh => (hfar δ hδ0 hδ4 τ hh).2.1)
    have c2 := decay_combine (X := deriv (deriv (psiDelta δ)) τ) (a := 5 / 2) hT0p (by norm_num) hτ hB20 hK.le
      (fun hh => (hn hh).2.2) (fun hh => (hfar δ hδ0 hδ4 τ hh).2.2)
    have p0 : 0 ≤ (1 + τ) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith) _
    have p1 : 0 ≤ (1 + τ) ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg (by linarith) _
    have p2 : 0 ≤ (1 + τ) ^ (-(5 / 2) : ℝ) := Real.rpow_nonneg (by linarith) _
    refine ⟨c0.trans ?_, c1.trans ?_, c2.trans ?_⟩
    · apply mul_le_mul_of_nonneg_right _ p0; linarith
    · apply mul_le_mul_of_nonneg_right _ p1; linarith
    · apply mul_le_mul_of_nonneg_right _ p2; linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE0.e0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e0

end FormalResearch.ModularBootstrap.FiveTerm.UpperE0
