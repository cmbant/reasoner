module

public import FormalResearch.ModularBootstrap.Integrality.HBIntegerGlue
public import FormalResearch.ModularBootstrap.Integrality.IntMain

/-!
# The integer crossing measure at the sites (`int:hb-integer`)

`integrality.tex`, Theorem INT-3HB (`int:hb-integer`), proof: from a real crossing measure on
`S ∪ [T, ∞)` with ray reserve and masses `≥ 1` at the sites, `hb_round_measure` rounds the sites down to
integers (`σ`) and leaves a real ray `λ` with half the reserve; `int:atom` (`int_atom_lam`, with the
quadratic floor `640 (M+1)²`) replaces `λ` by an integer counting measure `ν_ℤ` on `[T, ∞)` with the same
thermal moments, and `σ + ν_ℤ` is an integer crossing measure on `S ∪ [T, ∞)`.

`hb_integer_measure`: the deterministic form of this step at one charge, with the quantitative
hypotheses of the paper (kernel bound, repair bounds, first-shell inequality).

All statements are **proved**.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Mixtures

/-- **The integer crossing measure at the sites** (`int:hb-integer`, proof; deterministic form).
There are `K > 0` and `a₁` (depending only on `C`) such that, for `a ≥ a₁`, a crossing measure `meas` on
`S ∪ [T, ∞)` (`S ⊆ [B₀, T)`, `B₀ ≥ max 1 w`) with masses `≥ 1` at the sites and ray reserve `δ ρ`
yields an integer counting crossing measure on `S ∪ [T, ∞)` with mass `≥ 1` at every site, provided the kernel bound `hK`, the
density bounds `hposT`, `htail` (the repair of the fractional site defect uses at most half of the
reserve) and the first-shell inequality `h1` hold with the density floor `cv · ρ_core`. -/
theorem hb_integer_measure (C : CommonSource) :
    ∃ K a₁ : ℝ, 0 < K ∧ ∀ {a B0 T Bw δ Kk cv : ℝ} (S : Finset ℝ) (M : ℕ),
      a₁ ≤ a → max 1 (C.src.w : ℝ) ≤ B0 → B0 ≤ T → a / 8 ≤ T → T < Bw →
      0 < δ / 2 → δ / 2 ≤ 1 → 0 ≤ cv →
      (∀ s, T ≤ s → cv * rhoLowerCore C.src.w a s ≤ C.src.cardyDensity a s) →
      (∀ x ∈ S, B0 ≤ x ∧ x < T) →
      ∀ meas : SourceCrossingMeasure C.src a,
        meas.ν ((S : Set ℝ) ∪ Ici T)ᶜ = 0 →
        ENNReal.ofReal δ • sourceRayMeasure C.src a T ≤ meas.ν →
        (∀ x ∈ S, 1 ≤ meas.ν.real {x}) →
        (∀ x ∈ S, ∀ t ∈ Icc T Bw, |cellKernel M T Bw x t| ≤ Kk) →
        (S.card : ℝ) * Kk ≤ δ / 2 * (cv * rhoLowerCore C.src.w a T) →
        (∀ t, Bw < t →
          2 * π * ((S.card : ℝ) + (Bw - T) * ((S.card : ℝ) * Kk)) *
              (t / B0) ^ (((C.src.w - 1 : ℕ) : ℝ) / 2) *
            (min 1 ((2 * π * Real.exp 1 * ((Bw - B0) / 2) * Real.sqrt t /
                  (((M + 1 : ℕ) : ℝ) * Real.sqrt B0)) ^ (M + 1)) +
              sonineRepairConst * Real.exp (sonineRepairConst * (Bw + C.src.w)) *
                (2 * π * Real.exp 1 * ((Bw - B0) / 2) * Real.sqrt Bw /
                  (((M + 1 : ℕ) : ℝ) * Real.sqrt B0)) ^ (M + 1)) ≤
            δ / 2 * (cv * rhoLowerCore C.src.w a t)) →
        9 / 2 ≤ 4 * π * Real.sqrt (a * T) → 0 < Real.log (a * T) →
        5120 * (K + 3) ^ 2 * (a + T + 2 + Real.log (1 / (δ / 2)) + (C.src.w : ℝ)) ^ 2 ≤
          δ / 2 * cv * rhoLowerCore C.src.w a T * (Real.log (a * T)) ^ 2 →
        ∃ measZ : SourceCrossingMeasure C.src a,
          measZ.ν ((S : Set ℝ) ∪ Ici T)ᶜ = 0 ∧ IsIntegerCounting measZ.ν ∧
            ∀ x ∈ S, 1 ≤ measZ.ν.real {x} := by
  obtain ⟨K, a₁, hK, ha₁, hatom⟩ := int_atom_lam C sufficientMomentFloor_cheb_filtered
  refine ⟨K, max a₁ (max 1 (C.src.w : ℝ)), hK, ?_⟩
  intro a B0 T Bw δ Kk cv S M ha hB0w hB0T hTa8 hTBw hδ0 hδ1 hcv hρ hS meas hsupp hres hm1 hKk hposT
    htail hx hlm h1
  have ha1 : a₁ ≤ a := (le_max_left _ _).trans ha
  have haw : max 1 (C.src.w : ℝ) ≤ a := (le_max_right _ _).trans ha
  have ha0 : C.a₀ ≤ a := (le_max_left _ _).trans (ha₁.trans ha1)
  have hB0 : 0 < B0 := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hB0w)
  have hT0 : 0 < T := hB0.trans_le hB0T
  have ha8 : 8 ≤ a := (by norm_num : (8 : ℝ) ≤ 24).trans ((le_max_right _ _).trans ha₁ |>.trans ha1)
  have hδ : 0 < δ := by linarith
  have hw1 : 1 ≤ C.src.w := C.src.hw
  -- the cell kernel rounding
  have hρT : ∀ t ∈ Icc T Bw, (S.card : ℝ) * Kk ≤ δ / 2 * C.src.cardyDensity a t := by
    intro t ht
    have h1 := rhoLowerCore_mono (w := C.src.w) hw1 ha8 hTa8 ht.1
    have h2 := hρ t ht.1
    calc (S.card : ℝ) * Kk ≤ δ / 2 * (cv * rhoLowerCore C.src.w a T) := hposT
      _ ≤ δ / 2 * (cv * rhoLowerCore C.src.w a t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hcv) hδ0.le
      _ ≤ δ / 2 * C.src.cardyDensity a t := mul_le_mul_of_nonneg_left h2 hδ0.le
  have htail' : ∀ t, Bw < t →
      let N := (S.card : ℝ) + (Bw - T) * ((S.card : ℝ) * Kk)
      let h := (Bw - B0) / 2
      let m : ℕ := M + 1
      2 * π * N * (t / B0) ^ (((C.src.w - 1 : ℕ) : ℝ) / 2) *
          (min 1 ((2 * π * Real.exp 1 * h * Real.sqrt t / ((m : ℝ) * Real.sqrt B0)) ^ m) +
            sonineRepairConst * Real.exp (sonineRepairConst * (Bw + C.src.w)) *
              (2 * π * Real.exp 1 * h * Real.sqrt Bw / ((m : ℝ) * Real.sqrt B0)) ^ m) ≤
        δ / 2 * C.src.cardyDensity a t := by
    intro t ht
    exact (htail t ht).trans (mul_le_mul_of_nonneg_left (hρ t (by linarith)) hδ0.le)
  obtain ⟨σ, lam, meas₁, h₁, hσint, hσsupp, hσ1, hlamsupp, hlamres⟩ :=
    hb_round_measure C (C.at_ ha0) hB0 hB0T hTBw hδ S hS meas hsupp hres hm1 M hKk hρT htail'
  have hlam_le : lam ≤ meas₁.ν := by rw [h₁]; exact Measure.le_add_left le_rfl
  have hσ_le : σ ≤ meas₁.ν := by rw [h₁]; exact Measure.le_add_right le_rfl
  have hfin := isFiniteMeasureOnCompacts_src C.src meas₁
  -- the counting bound for `lam`
  have hsuppB0 : meas₁.ν (Ici B0)ᶜ = 0 := by
    rw [h₁]
    have e1 : σ (Ici B0)ᶜ = 0 := by
      refine measure_mono_null (fun x hx => ?_) hσsupp
      intro hxS
      exact hx (Set.mem_Ici.2 (hS x (Finset.mem_coe.1 hxS)).1)
    have e2 : lam (Ici B0)ᶜ = 0 := by
      refine measure_mono_null (fun x hx => ?_) hlamsupp
      simp only [Set.mem_compl_iff, Set.mem_Ici, not_le] at hx ⊢
      linarith
    have e3 : (σ + lam) (Ici B0)ᶜ = σ (Ici B0)ᶜ + lam (Ici B0)ᶜ := rfl
    rw [e3, e1, e2, zero_add]
  have hcount := commonSource_counting_bound C (a := a) (T := B0) (max_le ha0 haw) hB0w meas₁ hsuppB0
  have hlamcount : ∀ R : ℝ, 1 ≤ R → lam.real (Icc T R) ≤
      3 * C.src.tv * R ^ ((C.src.w : ℝ) / 2) * Real.exp (6 * π * a + 4 * π * Real.sqrt (a * R)) := by
    intro R hR
    refine le_trans ?_ (hcount.2 R hR)
    have hfinI : meas₁.ν (Icc B0 R) ≠ ∞ := isCompact_Icc.measure_lt_top.ne
    calc lam.real (Icc T R) ≤ lam.real (Icc B0 R) :=
          measureReal_mono (Icc_subset_Icc_left hB0T)
            (ne_top_of_le_ne_top hfinI (hlam_le _))
      _ ≤ meas₁.ν.real (Icc B0 R) := ENNReal.toReal_mono hfinI (hlam_le _)
  have hlamlap : ∀ {β : ℝ}, 0 < β →
      IntegrableOn (fun t => Real.exp (-2 * π * β * t)) (Ici 0) lam :=
    fun {β} hβ => (meas₁.finite_laplace hβ).mono_measure hlam_le
  -- the shell floors
  have hfloor := shell_floor C.src.w (a := a) (T := T) (δ := δ / 2) (K := K) (cv := cv)
    (ρ := C.src.cardyDensity a) (by linarith) hT0 hδ0 hδ1 hK.le hcv hρ hx hlm h1
  have hord : ∀ k : ℕ, 1 ≤ k →
      K * (a + (T + ((k + 1 : ℕ) : ℝ)) + Real.log (1 / (δ / 2)) + (C.src.w : ℝ)) /
          Real.log (a * (T + ((k - 1 : ℕ) : ℝ))) ≤
        ((shellOrder K a T (δ / 2) C.src.w k : ℕ) : ℝ) := by
    intro k _
    have := Nat.le_ceil (K * (a + (T + ((k + 1 : ℕ) : ℝ)) + Real.log (1 / (δ / 2)) + (C.src.w : ℝ)) /
          Real.log (a * (T + ((k - 1 : ℕ) : ℝ))))
    unfold shellOrder
    push_cast at this ⊢
    linarith
  obtain ⟨νZ, hZsupp, hZint, hZlap, hZcross⟩ := hatom (a := a) (T := T) (δ := δ / 2) ha1 hTa8 hδ0 hδ1
    lam hlamlap hlamsupp hlamres hlamcount (shellOrder K a T (δ / 2) C.src.w)
    (fun k => Nat.succ_le_succ (Nat.zero_le _)) hord hfloor
  have hσ0 : σ (Iio 0) = 0 := by
    refine measure_mono_null (fun x hx => ?_) hσsupp
    intro hxS
    have := (hS x (Finset.mem_coe.1 hxS)).1
    have : (0 : ℝ) ≤ x := by linarith
    exact absurd (Set.mem_Iio.1 hx) (not_lt.2 this)
  have hνZ0 : νZ (Iio 0) = 0 := by
    refine measure_mono_null (fun x hx => ?_) hZsupp
    simp only [Set.mem_compl_iff, Set.mem_Ici, not_le]
    have := Set.mem_Iio.1 hx
    linarith
  obtain ⟨measZ, hmeasZ⟩ := exists_crossing_replace meas₁ h₁ hσ0 hνZ0 hZlap hZcross
  refine ⟨measZ, ?_, ?_, ?_⟩
  · rw [hmeasZ]
    have e1 : σ ((S : Set ℝ) ∪ Ici T)ᶜ = 0 :=
      measure_mono_null (show ((S : Set ℝ) ∪ Ici T)ᶜ ⊆ (S : Set ℝ)ᶜ from
        fun x hx hxS => hx (Or.inl hxS)) hσsupp
    have e2 : νZ ((S : Set ℝ) ∪ Ici T)ᶜ = 0 :=
      measure_mono_null (show ((S : Set ℝ) ∪ Ici T)ᶜ ⊆ (Ici T)ᶜ from
        fun x hx hxT => hx (Or.inr hxT)) hZsupp
    have e3 : (σ + νZ) ((S : Set ℝ) ∪ Ici T)ᶜ = σ ((S : Set ℝ) ∪ Ici T)ᶜ + νZ ((S : Set ℝ) ∪ Ici T)ᶜ :=
      rfl
    rw [e3, e1, e2, zero_add]
  · rw [hmeasZ]
    exact hσint.add_of_nonneg hZint hσ0 hνZ0
  · intro x hx
    have hfinZ := isFiniteMeasureOnCompacts_src C.src measZ
    have hfinx : measZ.ν {x} ≠ ∞ := isCompact_singleton.measure_lt_top.ne
    have hle : σ ≤ measZ.ν := by rw [hmeasZ]; exact Measure.le_add_right le_rfl
    have h1' : (1 : ℝ≥0∞) ≤ measZ.ν {x} := (hσ1 x hx).trans (hle _)
    have := ENNReal.toReal_mono hfinx h1'
    simpa [Measure.real] using this

/-- info: 'FormalResearch.ModularBootstrap.Integrality.hb_integer_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_integer_measure

end FormalResearch.ModularBootstrap.Integrality
