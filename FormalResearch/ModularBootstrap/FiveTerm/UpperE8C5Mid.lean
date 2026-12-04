module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Amp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Rw
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Quantile

/-!
# FIVE-U package E8, part 57: composing tip-gauge factors with the taper (step C5.2d, step 6)

`comp_all`: for `r > 0` and `ν_0` with `(5/2)(3ν_0/k_tip)^{2/3} ≤ r`, every family `f` that is `WOn B` with one constant `C` for all `B`
(all the `s`-variable factors: `vx_wOn`, `rdel_wOn`, `epsTip_wOn`, `phiF_weightOn` ...) gives the `WOn (3N)` function `a ↦ f (r/(χ̃_a - ξ_*))`
with constant `C K + C K² + C K` (`K` depends on `P` only).  `rdelA_wOn`: `R_δ(χ̃_a)` is `WOn (3N)`, `δ = δ(c)`.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign UpperE1

theorem comp_allOf (D : OuterStrip.OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 16) {r : ℝ} (hr : 0 < r)
    (hwin : 5 / 2 * (3 * P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ r) : ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ (f : ℝ → ℝ) (C : ℝ), (∀ B : ℝ, WOn B f C) →
      WOn (3 * (Nsplit P c : ℝ)) (fun a => f (r / (chiTildeOf D P c a - xiStar))) (C * K + C * K ^ 2 + C * K) := by
  obtain ⟨c1w, hc1w, hw⟩ := chiTildeOf_window D P hν
  obtain ⟨c1m, hc1m, hm⟩ := chiTildeOf_mono D P (by linarith [kTip_pos])
  obtain ⟨K, c1c, hK, hc1c, hc⟩ := chiTildeOf_comp D P (by linarith [kTip_pos])
  refine ⟨K, max (max c1w c1m) c1c, hK, le_trans hc1w ((le_max_left _ _).trans (le_max_left _ _)), fun c hcc f C hf => ?_⟩
  simp only [max_le_iff] at hcc
  obtain ⟨⟨hcw, hcm⟩, hcc1⟩ := hcc
  obtain ⟨hmono, hxi⟩ := hm c hcm
  set u1 := chiTildeOf D P c 1 - xiStar with hu1
  have hu1p : 0 < u1 := sub_pos.2 (hxi 1 le_rfl)
  exact hc c hcc1 _ (r / u1) r C f hr (div_pos hr hu1p) (hf _) (fun a ha haN =>
    ⟨by rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hr.ne']
        exact sub_le_sub_right (hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ha) ha) _,
      (hw c hcw a ha haN).trans hwin⟩)

theorem comp_all (P : CutoffParams) (hν : P.ν0 ≤ kTip / 16) {r : ℝ} (hr : 0 < r)
    (hwin : 5 / 2 * (3 * P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ r) : ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ (f : ℝ → ℝ) (C : ℝ), (∀ B : ℝ, WOn B f C) →
      WOn (3 * (Nsplit P c : ℝ)) (fun a => f (r / (chiTilde P c a - xiStar))) (C * K + C * K ^ 2 + C * K) := by
  obtain ⟨K, c1, hK, hc1, hc⟩ := comp_allOf OuterStrip.virasoroOuterTipDatum P hν hr hwin
  refine ⟨K, c1, hK, hc1, fun c hcc f C hf => ?_⟩
  have hfun := UpperE6.chiTildeOf_virasoro_fun P (show 0 < c by linarith)
  simpa only [hfun] using hc c hcc f C hf

/-- **`R_δ(χ̃_a^{(D)})` is `WOn (3N)`.** -/
theorem rdelAOf_wOn (D : OuterStrip.OuterTipDatum) :
    ∃ νs : ℝ, 0 < νs ∧ ∀ P : CutoffParams, P.ν0 ≤ νs → ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    WOn (3 * (Nsplit P c : ℝ)) (fun a => Rdel (delta P c) (chiTildeOf D P c a)) K := by
  obtain ⟨C, hC, hR⟩ := rdel_wOn (r := 1) one_pos
  have hk := kTip_pos
  refine ⟨min (kTip / 16) (kTip / 3 * (2 / 5 : ℝ) ^ (3 / 2 : ℝ)), lt_min (by positivity) (by positivity), fun P hν => ?_⟩
  have hν16 : P.ν0 ≤ kTip / 16 := hν.trans (min_le_left _ _)
  have hν0 := P.ν0_pos
  have hνr : 5 / 2 * (3 * P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ 1 := by
    have h1 : 3 * P.ν0 / kTip ≤ (2 / 5 : ℝ) ^ (3 / 2 : ℝ) := by
      rw [div_le_iff₀ hk]
      have := hν.trans (min_le_right _ _)
      nlinarith only [this, hk]
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    linarith only [h2]
  obtain ⟨K, c1, hK, hc1, hc⟩ := comp_allOf D P hν16 one_pos hνr
  refine ⟨C * K + C * K ^ 2 + C * K, max c1 ((16 * P.Kδ) ^ 2 + 1), by positivity, le_trans hc1 (le_max_left _ _), fun c hcc => ?_⟩
  simp only [max_le_iff] at hcc
  obtain ⟨hcc1, hcK⟩ := hcc
  have hKδ := P.Kδ_pos
  have hc1' : 1 < c := by
    have : 0 < (16 * P.Kδ) ^ 2 := by positivity
    linarith
  have hδp := delta_pos P hc1'
  have hδq := delta_lt_quarter P hcK
  have := hc c hcc1 (fun s => Rdel (delta P c) (xiStar + 1 / s)) C (fun B => hR B (delta P c) ⟨hδp, hδq.le⟩)
  refine this.congr_pos fun a _ => ?_
  simp only [div_div_cancel₀ one_ne_zero, add_sub_cancel]

/-- **`R_δ(χ̃_a)` is `WOn (3N)`.** -/
theorem rdelA_wOn : ∃ νs : ℝ, 0 < νs ∧ ∀ P : CutoffParams, P.ν0 ≤ νs → ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    WOn (3 * (Nsplit P c : ℝ)) (fun a => Rdel (delta P c) (chiTilde P c a)) K := by
  obtain ⟨νs, hνs, h⟩ := rdelAOf_wOn OuterStrip.virasoroOuterTipDatum
  refine ⟨νs, hνs, fun P hν => ?_⟩
  obtain ⟨K, c1, hK, hc1, hc⟩ := h P hν
  refine ⟨K, c1, hK, hc1, fun c hcc => ?_⟩
  have hfun := UpperE6.chiTildeOf_virasoro_fun P (show 0 < c by linarith)
  simpa only [hfun] using hc c hcc

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.comp_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms comp_all

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.rdelA_wOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rdelA_wOn

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
