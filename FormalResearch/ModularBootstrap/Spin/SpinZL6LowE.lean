module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL6Box
public import FormalResearch.ModularBootstrap.Spin.SpinZVirasoroD

/-!
# SPIN-Z Part L (L.6, low energies): the slice density bound and the reduction of `L6LowE`

`L6LowE K1` (`SpinZL6Box`) is the absolute mass of `H_n = nuTildeHn a Φ (6K) (3K)` against
`dν̃_V` on `{t < max(l6Low K1 a, 2)}`. The region has energies below `2`, where the density
bound `gg ≤ 2ρ_V` of `SpinZL4NuVShift` is not available. The density bound below holds on every
slice `E > |J|`, from `Da_le` alone, since `g(u) = D_a(2u)/√u ≤ 8π²√u e^{2π√(2au)}` and
`√(t_L t_R) ≤ E/2`. So no separate small-energy input is needed.

* `nuTildeDens_le_exp`: `ν̃_V`-density `≤ 32π⁴E exp(2π√(2a t_L) + 2π√(2a t_R))` on all slices.
* `L6LowSlice K1`: the pointwise slice bound for `H_n` below the cut (paper: `eq:L24a`,
  `N, M = O(log a)`). Proved from `SpinZEnclosures` in `SpinZL6LowUncovered` (`L6LowE_holds`).
* `L6LowE_of_slice`: `L6LowSlice K1 → L6LowE K1`, by `lintegral_nuTildeV_le_of_slice`.
-/

@[expose] public section

open scoped Real ENNReal
open MeasureTheory Set Filter

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

lemma nuTildeG_le_sqrt_exp {a u : ℝ} (ha : 2 ≤ a) (hu : 0 < u) :
    nuTildeG a u ≤ 8 * π ^ 2 * Real.sqrt u * Real.exp (2 * π * Real.sqrt (2 * a * u)) := by
  unfold nuTildeG
  rw [ite_eq_left hu]
  have h1 := Da_le ha (by linarith : (0 : ℝ) ≤ 2 * u)
  have e : Real.sqrt (a * (2 * u)) = Real.sqrt (2 * a * u) := by congr 1; ring
  rw [e] at h1
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  rw [div_le_iff₀ hs]
  have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu.le
  calc Da a (2 * u) ≤ 4 * π ^ 2 * (2 * u) * Real.exp (2 * π * Real.sqrt (2 * a * u)) := h1
    _ = 8 * π ^ 2 * Real.sqrt u * Real.exp (2 * π * Real.sqrt (2 * a * u)) * Real.sqrt u := by
      linear_combination (-(8 * π ^ 2 * Real.exp (2 * π * Real.sqrt (2 * a * u)))) * hsq

/-- The `ν̃_V` density on every slice `E > |J|` (no `E ≥ 2` condition). -/
lemma nuTildeDens_le_exp {a E : ℝ} {J : ℤ} (ha : 2 ≤ a) (hEJ : |(J : ℝ)| < E) :
    nuTildeDens a (sliceMap J E) ≤
      32 * π ^ 4 * E * Real.exp (2 * π * Real.sqrt (2 * a * ((E + (J : ℝ)) / 2)) +
        2 * π * Real.sqrt (2 * a * ((E - (J : ℝ)) / 2))) := by
  have h1 := abs_lt.mp hEJ
  have hu : 0 < (E + (J : ℝ)) / 2 := by linarith [h1.1]
  have hv : 0 < (E - (J : ℝ)) / 2 := by linarith [h1.2]
  have hE : 0 ≤ E := by linarith [h1.1, h1.2]
  have g1 := nuTildeG_le_sqrt_exp ha hu
  have g2 := nuTildeG_le_sqrt_exp ha hv
  have huv : Real.sqrt ((E + (J : ℝ)) / 2) * Real.sqrt ((E - (J : ℝ)) / 2) ≤ E / 2 := by
    rw [← Real.sqrt_mul hu.le]
    calc Real.sqrt ((E + (J : ℝ)) / 2 * ((E - (J : ℝ)) / 2)) ≤ Real.sqrt ((E / 2) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (J : ℝ)])
      _ = E / 2 := Real.sqrt_sq (by linarith)
  have hg0 : 0 ≤ nuTildeG a ((E - (J : ℝ)) / 2) := nuTildeG_nonneg ha _
  show nuTildeG a ((E + (J : ℝ)) / 2) * nuTildeG a ((E - (J : ℝ)) / 2) ≤ _
  calc nuTildeG a ((E + (J : ℝ)) / 2) * nuTildeG a ((E - (J : ℝ)) / 2)
      ≤ (8 * π ^ 2 * Real.sqrt ((E + (J : ℝ)) / 2) * Real.exp (2 * π * Real.sqrt (2 * a * ((E + (J : ℝ)) / 2)))) *
          (8 * π ^ 2 * Real.sqrt ((E - (J : ℝ)) / 2) * Real.exp (2 * π * Real.sqrt (2 * a * ((E - (J : ℝ)) / 2)))) :=
        mul_le_mul g1 g2 hg0 (by positivity)
    _ = 64 * π ^ 4 * (Real.sqrt ((E + (J : ℝ)) / 2) * Real.sqrt ((E - (J : ℝ)) / 2)) *
          (Real.exp (2 * π * Real.sqrt (2 * a * ((E + (J : ℝ)) / 2))) *
            Real.exp (2 * π * Real.sqrt (2 * a * ((E - (J : ℝ)) / 2)))) := by ring
    _ ≤ 64 * π ^ 4 * (E / 2) * (Real.exp (2 * π * Real.sqrt (2 * a * ((E + (J : ℝ)) / 2))) *
            Real.exp (2 * π * Real.sqrt (2 * a * ((E - (J : ℝ)) / 2)))) := by
        have : 0 ≤ 64 * π ^ 4 * (Real.exp (2 * π * Real.sqrt (2 * a * ((E + (J : ℝ)) / 2))) *
            Real.exp (2 * π * Real.sqrt (2 * a * ((E - (J : ℝ)) / 2)))) := by positivity
        nlinarith [huv, this]
    _ = 32 * π ^ 4 * E * Real.exp (2 * π * Real.sqrt (2 * a * ((E + (J : ℝ)) / 2)) +
          2 * π * Real.sqrt (2 * a * ((E - (J : ℝ)) / 2))) := by
        rw [Real.exp_add]; ring


/-- **The low-energy slice bound at `(N, μ) = (6K, 3K)`, `K = nuTildeK a`** (`L6`, the
`eq:L24a` first bound for `H_n`). For every slice `|J| < E < max(l6Low K₁ a, 2)` (all `E`, including
`E < 2`), `|H_n(t_L, t_R)| e^{2π(√(2a t_L) + √(2a t_R))} ≤ C a^{-23} M[Φ]`. Its cases are: the
scaled tip (`δ = κ_* - E/a` small, `spinZ_scaledTip_poly_full`), the box range
(`E/a ∈ [0.24, κ_*]`, `Δ ∈ [5·10⁻⁵, 0.072]`, `box_tip_all_gen`), the `b' ≤ r/4` range
(`spinZ_eqL18a`), and the L.4 deficit cases (`Δ < 5·10⁻⁵` with `E/a < κ_* - 10⁻⁴`, `E/a < 0.24`,
`Δ > 0.072`), which are `(6,1)`-specific. Proved from `SpinZEnclosures` in `SpinZL6LowUncovered`. -/
def L6LowSlice (K1 : ℝ) : Prop :=
  ∃ a0 C : ℝ, 0 < C ∧ 2 ≤ a0 ∧ ∀ a : ℝ, a0 ≤ a → ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
    ∀ (J : ℤ) (E : ℝ), |(J : ℝ)| < E → E < max (l6Low K1 a) 2 →
      |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) (sliceMap J E)| *
          Real.exp (2 * π * Real.sqrt (2 * a * ((E + J) / 2)) +
            2 * π * Real.sqrt (2 * a * ((E - J) / 2))) ≤
        C * (a ^ 23)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)

/-- **`L6LowE` from `L6LowSlice`** (`spinnotes:L6`, the low-energy region `t < max(l6Low, 2)`), by
the slice transfer `lintegral_nuTildeV_le_of_slice` with the density bound `nuTildeDens_le_exp`
valid on every slice. -/
theorem L6LowE_of_slice {K1 : ℝ} (hK1 : 0 < K1) (hS : L6LowSlice K1) : L6LowE K1 := by
  obtain ⟨a0, C, hC, ha0, hS⟩ := hS
  refine ⟨a0, 128 * π ^ 4 * C, mul_pos (by positivity) hC, fun a ha Φ hΦ => ?_⟩
  have ha2 : 2 ≤ a := le_trans ha0 ha
  have ha0' : 0 ≤ a := by linarith
  have hlog : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
  have hM0 : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
    integral_nonneg fun _ => abs_nonneg _
  have hΦc : Continuous (spinEvalT Φ) := continuous_spinEvalT hΦ
  have hT'pos : (0 : ℝ) < max (l6Low K1 a) 2 := lt_of_lt_of_le two_pos (le_max_right _ _)
  have hT'le : max (l6Low K1 a) 2 ≤ a := by
    refine max_le ?_ ha2
    have h1 : 0 ≤ K1 * a ^ ((1 : ℝ) / 3) * Real.log a ^ ((2 : ℝ) / 3) :=
      mul_nonneg (mul_nonneg hK1.le (Real.rpow_nonneg ha0' _)) (Real.rpow_nonneg hlog _)
    have h2 : kappaStar * a ≤ a := mul_le_of_le_one_left ha0' kappaStar_lt_one.le
    unfold l6Low
    linarith
  set T' : ℝ := max (l6Low K1 a) 2 with hT'def
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hMdef
  have hHm : Measurable fun q : ℝ × ℝ =>
      ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) q| :=
    (((measurable_nuTildeHn a (6 * nuTildeK a) (3 * nuTildeK a) hΦc.measurable).abs).ennreal_ofReal)
  have hSm : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 < T'} :=
    measurableSet_lt (measurable_fst.add measurable_snd) measurable_const
  set F : ℝ × ℝ → ENNReal := {p : ℝ × ℝ | p.1 + p.2 < T'}.indicator
    (fun q => ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) q|)
    with hF
  have hFm : Measurable F := hHm.indicator hSm
  have hc : ∀ (J : ℤ) (E : ℝ), |(J : ℝ)| < E → E < T' →
      F (sliceMap J E) * ENNReal.ofReal (nuTildeDens a (sliceMap J E)) ≤
        ENNReal.ofReal (32 * π ^ 4 * T' * (C * (a ^ 23)⁻¹ * M)) := by
    intro J E hJE hET
    have hsum : (sliceMap J E).1 + (sliceMap J E).2 = E := by simp only [sliceMap]; ring
    have hmem : sliceMap J E ∈ {p : ℝ × ℝ | p.1 + p.2 < T'} := by
      show (sliceMap J E).1 + (sliceMap J E).2 < T'
      rw [hsum]; exact hET
    rw [hF, Set.indicator_of_mem hmem, ← ENNReal.ofReal_mul (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hs := hS a ha hΦ J E hJE hET
    have hd := nuTildeDens_le_exp ha2 hJE
    have hE0 : 0 ≤ E := le_of_lt (lt_of_le_of_lt (abs_nonneg _) hJE)
    have hCM : 0 ≤ C * (a ^ 23)⁻¹ * M := mul_nonneg (mul_nonneg hC.le (by positivity)) hM0
    calc |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) (sliceMap J E)| *
          nuTildeDens a (sliceMap J E)
        ≤ |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) (sliceMap J E)| *
          (32 * π ^ 4 * E * Real.exp (2 * π * Real.sqrt (2 * a * ((E + J) / 2)) +
            2 * π * Real.sqrt (2 * a * ((E - J) / 2)))) :=
          mul_le_mul_of_nonneg_left hd (abs_nonneg _)
      _ = 32 * π ^ 4 * E * (|nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a)
            (sliceMap J E)| * Real.exp (2 * π * Real.sqrt (2 * a * ((E + J) / 2)) +
              2 * π * Real.sqrt (2 * a * ((E - J) / 2)))) := by ring
      _ ≤ 32 * π ^ 4 * E * (C * (a ^ 23)⁻¹ * M) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ 32 * π ^ 4 * T' * (C * (a ^ 23)⁻¹ * M) := by
          have hpi : 0 ≤ 32 * π ^ 4 := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hET.le hpi) hCM
  have key := lintegral_nuTildeV_le_of_slice (a := a) (T := T')
    (c := 32 * π ^ 4 * T' * (C * (a ^ 23)⁻¹ * M)) (mul_nonneg (mul_nonneg (by positivity) hT'pos.le)
      (mul_nonneg (mul_nonneg hC.le (by positivity)) hM0)) hT'pos hFm hc
  have hLHS : ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T'},
      ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
        ∂(nuTildeV a) = ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T'}, F p ∂(nuTildeV a) := by
    rw [hF, setLIntegral_indicator hSm, Set.inter_self]
  have hceil : (⌈T'⌉₊ : ℝ) ≤ T' + 1 := (Nat.ceil_lt_add_one hT'pos.le).le
  have hP : 2 * (⌈T'⌉₊ : ℝ) + 1 ≤ 4 * a := by linarith
  have hTT : T' * T' ≤ a ^ 2 := by nlinarith
  have hK : 0 ≤ 32 * π ^ 4 * (C * (a ^ 23)⁻¹ * M) := by
    have : 0 ≤ C * (a ^ 23)⁻¹ * M := mul_nonneg (mul_nonneg hC.le (by positivity)) hM0
    positivity
  have hq : a ^ 3 * (a ^ 23)⁻¹ = (a ^ 20)⁻¹ := by
    field_simp
  have hnum : 32 * π ^ 4 * T' * (C * (a ^ 23)⁻¹ * M) * T' * (2 * (⌈T'⌉₊ : ℝ) + 1) ≤
      128 * π ^ 4 * C * (a ^ 20)⁻¹ * M := by
    calc 32 * π ^ 4 * T' * (C * (a ^ 23)⁻¹ * M) * T' * (2 * (⌈T'⌉₊ : ℝ) + 1)
        = (32 * π ^ 4 * C * M * (a ^ 23)⁻¹) * (T' * T') * (2 * (⌈T'⌉₊ : ℝ) + 1) := by ring
      _ ≤ (32 * π ^ 4 * C * M * (a ^ 23)⁻¹) * a ^ 2 * (4 * a) := by
          have hK2 : 0 ≤ 32 * π ^ 4 * C * M * (a ^ 23)⁻¹ := by
            have : 0 ≤ 32 * π ^ 4 * C * M := by
              have := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 32 * π ^ 4) hC.le) hM0
              exact this
            exact mul_nonneg this (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hTT hK2) hP (by positivity)
            (mul_nonneg hK2 (by positivity))
      _ = 128 * π ^ 4 * C * M * (a ^ 3 * (a ^ 23)⁻¹) := by ring
      _ = 128 * π ^ 4 * C * (a ^ 20)⁻¹ * M := by rw [hq]; ring
  calc ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < max (l6Low K1 a) 2},
        ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
          ∂(nuTildeV a)
      = ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T'}, F p ∂(nuTildeV a) := hLHS
    _ ≤ ENNReal.ofReal (32 * π ^ 4 * T' * (C * (a ^ 23)⁻¹ * M) * T' * (2 * (⌈T'⌉₊ : ℝ) + 1)) := key
    _ ≤ ENNReal.ofReal (128 * π ^ 4 * C * (a ^ 20)⁻¹ * M) := ENNReal.ofReal_le_ofReal hnum


/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.nuTildeG_le_sqrt_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.nuTildeG_le_sqrt_exp

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.nuTildeDens_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.nuTildeDens_le_exp

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.L6LowE_of_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.L6LowE_of_slice

end FormalResearch.ModularBootstrap.Spin.SpinZ
