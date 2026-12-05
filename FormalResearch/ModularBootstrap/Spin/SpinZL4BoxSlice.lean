module

public import FormalResearch.ModularBootstrap.Spin.SpinZL4BoxK43
public import FormalResearch.ModularBootstrap.Spin.SpinZL4PartI

/-!
# SPIN-Z Part L (L7i): the case-(b) slice bound `L4PartIBoxSlice` from `SpinZEnclosures`

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.4 (`spinnotes:L4`),
Part I against `dν_V`, case (b) (ii)-(iii): `Δ' ∈ [5·10⁻⁵, 0.072]`, `0.24 a ≤ t' < T_cut`.

* `box_tip_all`: the tip bound `‖tipRow a Φ 6 1 j Δ (b_t(κ', Δ))‖ ≤ C a⁶ e^{-ca} M[Φ]` for
  `Δ = j/(2a) ∈ [5·10⁻⁵, 0.072]`, `κ' ∈ [0.24, κ_*]` (`box_tip_k42` and `box_tip_k43`).
* `l4PartIBoxSlice_of_enclosures`: `L4PartIBoxSlice` (the formerly named hypothesis) from
  `SpinZEnclosures`: the tip row at `b' = b_t(κ', Δ')` (`κ' = t'/a`) times `e^{-2Y(x')}`,
  the polynomial factor `a⁶ e^{-ca}` absorbed in `a^{-D}`.
* `l4PartINuV_unconditional`, `spinZ_L4_unconditional`, `spinZ_L4_core_unconditional`,
  `spinZ_L4_thr_unconditional`, `spinZ_L4_gap_unconditional`: Lemma L.4 from `SpinZAuxEnclosure` and
  `SpinZEnclosures` only.

Class: proved from `SpinZEnclosures`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-- **The tip bound on the whole medium-spin range, on a disc**: `box_tip_all_gen` at any `b'` with
`‖b' - b_t(κ', Δ)‖ ≤ R/4`; with `κ' = κ_*` the disc reaches points `b' > b_t(κ_*, Δ)`, i.e. slices
with `t > κ_* a`. -/
theorem box_tip_all_disc (E : SpinZEnclosures) :
    ∃ C c R : ℝ, 0 < C ∧ 0 < c ∧ 0 < R ∧
      ∀ {a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {Δ κ' : ℝ} {b' : ℂ},
        100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → SpinTestClass a Φ →
        Δ = (j : ℝ) / (2 * a) → 1 / 20000 ≤ Δ → Δ ≤ 72 / 1000 →
        κ' ∈ Icc kLo kappaStar →
        ‖b' - ((btOf κ' Δ : ℝ) : ℂ)‖ ≤ R / 4 →
        ‖tipRow a Φ N μ j Δ b'‖ ≤
          C * a ^ 6 * Real.exp (-(c * a)) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C1, c1, R1, hC1, hc1, hR1, h1⟩ := box_tip_k42_disc E
  obtain ⟨C2, c2, R2, hC2, hc2, hR2, h2⟩ := box_tip_k43_disc E
  refine ⟨C1 + C2, min c1 c2, min R1 R2, by positivity, lt_min hc1 hc2, lt_min hR1 hR2, ?_⟩
  intro a N μ j Φ Δ κ' b' ha hN6 hN1 hμ hNμ hΦ hΔ hΔ0 hΔ1 hκ' hb'
  have ha0 : 0 < a := by linarith
  have hI : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := integral_nonneg fun _ => abs_nonneg _
  have hpa : 0 ≤ a ^ 6 := by positivity
  rcases le_total Δ (38 / 10000) with hs | hs
  · refine (h1 ha hN6 hN1 hμ hNμ hΦ hΔ hΔ0 hs hκ' (hb'.trans (by have := min_le_left R1 R2; linarith))).trans ?_
    have e : Real.exp (-(c1 * a)) ≤ Real.exp (-(min c1 c2 * a)) :=
      Real.exp_le_exp.2 (by nlinarith [min_le_left c1 c2])
    have : C1 * a ^ 6 * Real.exp (-(c1 * a)) ≤ (C1 + C2) * a ^ 6 * Real.exp (-(min c1 c2 * a)) := by
      gcongr
      linarith
    exact mul_le_mul_of_nonneg_right this hI
  · refine (h2 ha hN6 hN1 hμ hNμ hΦ hΔ hs hΔ1 hκ' (hb'.trans (by have := min_le_right R1 R2; linarith))).trans ?_
    have e : Real.exp (-(c2 * a)) ≤ Real.exp (-(min c1 c2 * a)) :=
      Real.exp_le_exp.2 (by nlinarith [min_le_right c1 c2])
    have : C2 * a ^ 6 * Real.exp (-(c2 * a)) ≤ (C1 + C2) * a ^ 6 * Real.exp (-(min c1 c2 * a)) := by
      gcongr
      linarith
    exact mul_le_mul_of_nonneg_right this hI


/-- **The tip bound on the whole medium-spin range** `Δ ∈ [5·10⁻⁵, 0.072]`, `κ' ∈ [0.24, κ_*]`. -/
theorem box_tip_all_gen (E : SpinZEnclosures) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {Δ κ' : ℝ},
        100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → SpinTestClass a Φ →
        Δ = (j : ℝ) / (2 * a) → 1 / 20000 ≤ Δ → Δ ≤ 72 / 1000 →
        κ' ∈ Icc kLo kappaStar →
        ‖tipRow a Φ N μ j Δ ((btOf κ' Δ : ℝ) : ℂ)‖ ≤
          C * a ^ 6 * Real.exp (-(c * a)) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C, c, R, hC, hc, hR, h⟩ := box_tip_all_disc E
  refine ⟨C, c, hC, hc, fun {a N μ j Φ Δ κ'} ha hN6 hN1 hμ hNμ hΦ hΔ hΔ0 hΔ1 hκ' => ?_⟩
  exact h ha hN6 hN1 hμ hNμ hΦ hΔ hΔ0 hΔ1 hκ' (by rw [sub_self, norm_zero]; linarith)

/-- **The tip bound on the whole medium-spin range** `Δ ∈ [5·10⁻⁵, 0.072]`, `κ' ∈ [0.24, κ_*]`,
the `(N, μ) = (6, 1)` instance of `box_tip_all_gen`. -/
theorem box_tip_all (E : SpinZEnclosures) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {a : ℝ} {j : ℕ} {Φ : ℝ × ℝ → ℝ} {Δ κ' : ℝ},
        100 ≤ a → SpinTestClass a Φ → Δ = (j : ℝ) / (2 * a) → 1 / 20000 ≤ Δ → Δ ≤ 72 / 1000 →
        κ' ∈ Icc kLo kappaStar →
        ‖tipRow a Φ 6 1 j Δ ((btOf κ' Δ : ℝ) : ℂ)‖ ≤
          C * a ^ 6 * Real.exp (-(c * a)) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C, c, hC, hc, h⟩ := box_tip_all_gen E
  refine ⟨C, c, hC, hc, fun {a j Φ Δ κ'} ha hΦ hΔ hΔ0 hΔ1 hκ' =>
    h ha (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith) hΦ hΔ hΔ0 hΔ1 hκ'⟩

set_option maxHeartbeats 1000000 in
/-- **`L4PartIBoxSlice` (Lemma L.4, Part I, case (b)(ii)-(iii))** from `SpinZEnclosures`: for every
`D` there are `K₀ = 1`, `C = 1` such that for `K ≥ 1` and all large `a`, `Φ ∈ SpinTestClass a`,
`x ∈ Ω_0^ℤ`, shifts `n` with `5·10⁻⁵ ≤ Δ' ≤ 0.072`, `0.24 a ≤ t' < T_cut`,
`partITerm Φ T_cut x n ≤ a^{-D} M[Φ] e^{-2Y(x')}`. -/
theorem l4PartIBoxSlice_of_enclosures (E : SpinZEnclosures) : L4PartIBoxSlice := by
  intro D
  obtain ⟨C, c, hC, hc, h⟩ := box_tip_all E
  set nD : ℕ := ⌈max D 0⌉₊ with hnD
  have e1 := poly_exp_small (6 + nD) hc C (ε := 1) one_pos
  obtain ⟨a1, ha1⟩ := eventually_atTop.1 (e1.and (eventually_ge_atTop (100 : ℝ)))
  refine ⟨1, 1, le_rfl, zero_le_one, fun K hK => ⟨a1, ?_⟩⟩
  intro a ha Φ hΦ x hx n hΔ0 hΔ1 h24 hcut
  obtain ⟨hpe, ha100⟩ := ha1 a ha
  have ha0 : 0 < a := by linarith
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  set Ye : ℝ := Real.exp (-(2 * (π * (√(2 * a * (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))) +
    √(2 * a * (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))))))) with hYe
  have hYe0 : 0 < Ye := Real.exp_pos _
  set tL : ℝ := x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ) with htL
  set tR : ℝ := x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ) with htR
  have htL0 : 0 ≤ tL := by
    have := Nat.cast_nonneg (α := ℝ) n.1; have := Nat.cast_nonneg (α := ℝ) n.2.2
    linarith [hx.1]
  have htR0 : 0 ≤ tR := by
    have := Nat.cast_nonneg (α := ℝ) n.2.1; have := Nat.cast_nonneg (α := ℝ) n.2.2
    linarith [hx.2.1]
  obtain ⟨s, hs0, hs1, hs3, hδs⟩ := l4Delta_eq_sq (K := K) (a := a) (by linarith)
  have hδc0 : 0 ≤ l4Delta K a := by rw [hδs]; positivity
  have hδcpos : 0 < l4Delta K a := by rw [hδs]; have := hK; positivity
  have hκle : l4Kappa K a ≤ kappaStar := by unfold l4Kappa; linarith
  have hε0 : 0 < l4Eps K a := by unfold l4Eps; positivity
  have hTcut : l4Tcut K a ≤ (l4Kappa K a - 5 / 2 * l4Eps K a) * a := le_of_eq rfl
  obtain ⟨j', b', habs, hjΔ, hΔ0', hΔκ, hΔ1', hb'0, hb'lt, hbt_pos, hbtx, hξ_ge, hξ_le_one, hY,
    hb'def⟩ := partI_geom (a := a) (by linarith) hε0 hκle hTcut hx n hcut
  set Δ : ℝ := partIDelta a x n with hΔdef
  have hΔeq : Δ = |tL - tR| / (2 * a) := rfl
  set κ' : ℝ := (tL + tR) / a with hκ'def
  have hκ'lo : kLo ≤ κ' := by
    rw [hκ'def, le_div_iff₀ ha0]; unfold kLo; linarith
  have hκ'hi : κ' ≤ kappaStar := by
    rw [hκ'def, div_le_iff₀ ha0]
    have h1 := l4Tcut_eq_kappa K a
    have h2 : l4Tcut K a ≤ kappaStar * a := by rw [h1]; nlinarith
    linarith
  have hb'eq : b' = btOf κ' Δ := by
    rw [hb'def]
    unfold btOf
    have h2 : κ' - 2 * Δ = 2 * min tL tR / a := by
      rw [hκ'def, hΔeq]
      have := tL_add_tR_sub_abs (tL := tL) (tR := tR)
      field_simp
      linarith
    rw [h2, max_eq_right (div_nonneg (mul_nonneg two_pos.le (le_min htL0 htR0)) ha0.le)]
    congr 1
    field_simp
    ring
  have htip := h (a := a) (j := j') (Φ := Φ) (Δ := Δ) (κ' := κ') ha100 hΦ hjΔ.symm (by linarith) hΔ1
    ⟨hκ'lo, hκ'hi⟩
  rw [← hb'eq] at htip
  have hrow : ‖tipRow a Φ 6 1 j' Δ (b' : ℂ)‖ = ‖h8F a Φ 6 1 j' (b' : ℂ)‖ * Real.exp (12 * a * spinL Δ b') := by
    rw [norm_tipRow, spinLC_ofReal hΔ0' hb'0]
  have hYΔ : Real.exp (12 * a * spinL Δ b') = (Ye)⁻¹ := by
    rw [hY, hYe, ← Real.exp_neg, neg_neg]
  have hh8 : ‖h8F a Φ 6 1 j' (b' : ℂ)‖ = ‖tipRow a Φ 6 1 j' Δ (b' : ℂ)‖ * Ye := by
    rw [hrow, hYΔ]; field_simp
  have hpart : partITerm Φ (l4Tcut K a) x n = ‖h8F a Φ 6 1 j' (b' : ℂ)‖ := by
    unfold partITerm
    simp only [← htL, ← htR, hcut, ↓reduceIte]
    exact habs hΦ
  have hinv : (a ^ nD)⁻¹ ≤ a ^ (-D) := rpow_neg_ge_inv_pow (by linarith)
  have hX : C * a ^ 6 * Real.exp (-(c * a)) ≤ a ^ (-D) := by
    refine le_trans ?_ hinv
    rw [← one_div, le_div_iff₀ (by positivity)]
    have : C * a ^ 6 * Real.exp (-(c * a)) * a ^ nD =
        C * (a ^ (6 + nD) * Real.exp (-(c * a))) := by rw [pow_add]; ring
    rw [this]; exact hpe
  rw [hpart, hh8]
  calc ‖tipRow a Φ 6 1 j' Δ (b' : ℂ)‖ * Ye ≤ (C * a ^ 6 * Real.exp (-(c * a)) * M) * Ye :=
        mul_le_mul_of_nonneg_right htip hYe0.le
    _ ≤ (a ^ (-D) * M) * Ye := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hX hM0) hYe0.le
    _ = (1 * a ^ (-D) * M) * Ye := by ring

/-- **Lemma L.4 (`spinnotes:L4`)**, in the form of the paper, from `SpinZAuxEnclosure` and
`SpinZEnclosures` only (no Part I hypothesis left). -/
theorem spinZ_L4_unconditional (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) :
    ∃ K c0 : ℝ, 1 ≤ K ∧ ∀ a : ℝ, c0 ≤ a → ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      0 ≤ spinPhiVac a Φ → 0 < ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) →
      ¬ ∀ p ∈ narOmega,
        kappaStar * a - K * a ^ ((1 : ℝ) / 3) * Real.log a ^ ((2 : ℝ) / 3) ≤ p.1 + p.2 →
          0 ≤ spinEvalT Φ p :=
  spinZ_L4_of_box E E' (l4PartIBoxSlice_of_enclosures E')

/-- **`L4PartINuV` (Part I against `dν_V`)** from `SpinZEnclosures` only. -/
theorem l4PartINuV_unconditional (E' : SpinZEnclosures) : L4PartINuV :=
  l4PartINuV_of_box E' (l4PartIBoxSlice_of_enclosures E')

/-- `spinZ_L4_core` from `SpinZAuxEnclosure` and `SpinZEnclosures` only. -/
theorem spinZ_L4_core_unconditional (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) :
    ∃ K c0 : ℝ, 1 ≤ K ∧ ∀ a : ℝ, c0 ≤ a → ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      (∀ p ∈ narOmega, l4T K a ≤ p.1 + p.2 → 0 ≤ spinEvalT Φ p) →
      spinPhiVac a Φ + (1 / 2) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) ≤ 0 :=
  spinZ_L4_core_of_box E E' (l4PartIBoxSlice_of_enclosures E')

/-- `spinZ_L4_thr` from `SpinZAuxEnclosure` and `SpinZEnclosures` only. -/
theorem spinZ_L4_thr_unconditional (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) :
    ∃ K c0 : ℝ, 1 ≤ K ∧ ∀ a : ℝ, c0 ≤ a →
      {T : ℝ | 0 < T ∧ ∃ Φ, SpinIsFeasible (SpinTestClass a) integerSpinCone a T Φ}.Nonempty →
      kappaStar * a - K * a ^ ((1 : ℝ) / 3) * Real.log a ^ ((2 : ℝ) / 3) ≤
        spinThrInf (SpinTestClass a) integerSpinCone a :=
  spinZ_L4_thr_of_box E E' (l4PartIBoxSlice_of_enclosures E')

/-- `spinZ_L4_gap` (`eq:L22`) from `SpinZAuxEnclosure` and `SpinZEnclosures` only. -/
theorem spinZ_L4_gap_unconditional (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) :
    ∃ K c0 : ℝ, 1 ≤ K ∧ ∀ c : ℝ, c0 ≤ c →
      {T : ℝ | 0 < T ∧ ∃ Φ, SpinIsFeasible (SpinTestClass ((c - 1) / 12)) integerSpinCone
        ((c - 1) / 12) T Φ}.Nonempty →
      (1 + kappaStar) * ((c - 1) / 12) - K * ((c - 1) / 12) ^ ((1 : ℝ) / 3) *
          Real.log ((c - 1) / 12) ^ ((2 : ℝ) / 3) ≤ spinDeltaInt c :=
  spinZ_L4_gap_of_box E E' (l4PartIBoxSlice_of_enclosures E')

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.box_tip_all_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.box_tip_all_disc

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.box_tip_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.box_tip_all

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l4PartIBoxSlice_of_enclosures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l4PartIBoxSlice_of_enclosures

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L4_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L4_unconditional

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l4PartINuV_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l4PartINuV_unconditional

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L4_core_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L4_core_unconditional

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L4_thr_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L4_thr_unconditional

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L4_gap_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L4_gap_unconditional


/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.box_tip_all_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.box_tip_all_gen

end FormalResearch.ModularBootstrap.Spin.SpinZ
